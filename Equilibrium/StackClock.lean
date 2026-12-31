import Equilibrium.StackMachine

/-!
# A polynomial clock for a stack program on its valid inputs

A pair of unary counters is initialized for each nesting level, by one
round trip through the input. Each level repeats the enclosed command
n+1 times, then restores its own counters. The simulated machine freezes
on a halt. Thus a malformed input can never cause a timeout of the
clocked machine, irrespective of how the original program behaves.
-/
namespace Equilibrium.Complexity.Stack
noncomputable section
open scoped Classical
namespace Clock

variable {I : Type} {b : ℕ}

abbrev Registers (I : Type) (b : ℕ) := I ⊕ Fin (b+1) × Bool
abbrev Counts (b : ℕ) := Fin (b+1) × Bool → ℕ
def bank (s : Bank I) (u : Counts b) : Bank (Registers I b) :=
  Sum.elim s (fun p => List.replicate (u p) true)

def patch (u : Counts b) (j : Fin (b+1)) (l r : ℕ) : Counts b :=
  fun p => if p.1 = j then if p.2 then r else l else u p

def go (j : Fin (b+1)) (dir : Bool) : Heads (Registers I b) → Bool :=
  fun h => (h (.inr (j,dir))).isSome

def shift (j : Fin (b+1)) (dir : Bool) : Heads (Registers I b) → Registers I b → Op
  | _, .inl _ => .keep
  | _, .inr p => if p.1 = j then if p.2 = dir then .pop else .push true else .keep

theorem shift_right (j : Fin (b+1)) (s : Bank I) (u : Counts b) (l r : ℕ) :
    act (shift j false) (bank s (patch u j (l+1) r)) =
      bank s (patch u j l (r+1)) := by
  funext k
  rcases k with k|⟨k,d⟩
  · rfl
  · by_cases h : k = j <;> cases d <;>
      simp [act,shift,bank,patch,h,Op.act,List.replicate_succ]

theorem shift_left (j : Fin (b+1)) (s : Bank I) (u : Counts b) (l r : ℕ) :
    act (shift j true) (bank s (patch u j l (r+1))) =
      bank s (patch u j (l+1) r) := by
  funext k
  rcases k with k|⟨k,d⟩
  · rfl
  · by_cases h : k = j <;> cases d <;>
      simp [act,shift,bank,patch,h,Op.act,List.replicate_succ]

def restore (j : Fin (b+1)) : Cmd (Registers I b) :=
  .loop (go j true) (.step (shift j true))

theorem restore_runs (j : Fin (b+1)) (s : Bank I) (u : Counts b) (l r : ℕ) :
    Runs (restore j) (bank s (patch u j l r)) (bank s (patch u j (l+r) 0)) (2*r+1) := by
  induction r generalizing l with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero]
    exact .stop (by simp [go,tops,bank,patch])
  | succ r ih =>
    rw [show 2*(r+1)+1 = 1+1+(2*r+1) by omega,show l+(r+1) = l+1+r by omega]
    have h := Runs.step (shift j true) (bank s (patch u j l (r+1)))
    rw [shift_left] at h
    exact .more (by simp [go,tops,bank,patch,List.replicate_succ]) h (ih (l+1))

def sweep (j : Fin (b+1)) (c : Cmd (Registers I b)) : Cmd (Registers I b) :=
  .loop (go j false) (.seq (.step (shift j false)) c)

theorem sweep_runs (j : Fin (b+1)) (s : Bank I) (u : Counts b) (l r : ℕ)
    (c : Cmd (Registers I b)) (g : Bank I → Bank I) (d : ℕ)
    (inside : ∀ s l r, Runs c (bank s (patch u j l r)) (bank (g s) (patch u j l r)) d) :
    Runs (sweep j c) (bank s (patch u j l r))
      (bank (g^[l] s) (patch u j 0 (r+l))) (l*(d+2)+1) := by
  induction l generalizing s r with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_mul,Function.iterate_zero_apply]
    exact .stop (by simp [go,tops,bank,patch])
  | succ l ih =>
    rw [show (l+1)*(d+2)+1 = 1+(1+d)+(l*(d+2)+1) by rw [Nat.succ_mul]; omega,
      show r+(l+1) = r+1+l by omega,Function.iterate_succ_apply]
    have h := Runs.step (shift j false) (bank s (patch u j (l+1) r))
    rw [shift_right] at h
    exact .more (by simp [go,tops,bank,patch,List.replicate_succ])
      (.seq h (inside _ _ _)) (ih (g s) (r+1))


def liftStep (f : Heads I → I → Op) : Heads (Registers I b) → Registers I b → Op :=
  fun h => Sum.elim (f (h ∘ Sum.inl)) (fun _ => .keep)

theorem one (f : Heads I → I → Op) (s : Bank I) (u : Counts b) :
    Runs (.step (liftStep f)) (bank s u) (bank (act f s) u) 1 := by
  have eq : act (liftStep f) (bank s u) = bank (act f s) u := by
    funext j
    cases j <;> rfl
  rw [← eq]
  exact .step _ _

def ready (k n : ℕ) (u : Counts b) :=
  ∀ j : Fin (b+1), j.val < k → u (j,false) = n ∧ u (j,true) = 0

def time (a n : ℕ) : ℕ → ℕ
  | 0 => a+1
  | k+1 => time a n k + (n*(time a n k + 2)+1 + (2*n+1))

theorem time_le (a n k : ℕ) : time a n k ≤ budget (a+1+4*k) k n := by
  unfold budget
  induction k with
  | zero => simp [time]
  | succ k ih =>
    rw [time,pow_succ]
    have ha := Nat.mul_le_mul_right (n+1) ih
    have hb := Nat.mul_le_mul_right (n+1)
      (show 1 ≤ (n+1)^k from Nat.one_le_pow _ _ (by omega))
    linarith only [ha,hb]

/-- A fixed command performing (a+1)(n+1)^k transitions on the main bank.
Only levels below k need be initialized on entry. -/
theorem tower (f : Heads I → I → Op) (a k : ℕ) (le : k ≤ b+1) :
    ∃ c : Cmd (Registers I b), ∀ (n : ℕ) (s : Bank I) (u : Counts b), ready k n u →
      Runs c (bank s u) (bank ((act f)^[budget (a+1) k n] s) u) (time a n k) := by
  induction k with
  | zero =>
    simp only [time,budget,pow_zero,mul_one]
    induction a with
    | zero => exact ⟨.step (liftStep f),fun _ s u _ => one f s u⟩
    | succ a ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨.seq c (.step (liftStep f)),fun n s u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact .seq (hc n s u hu) (one _ _ _)
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    let j : Fin (b+1) := ⟨k,le⟩
    refine ⟨.seq c (.seq (sweep j c) (restore j)),fun n s u hu => ?_⟩
    let g := (act f)^[budget (a+1) k n]
    have init : patch u j n 0 = u := by
      obtain ⟨hl,hr⟩ := hu j (Nat.lt_succ_self k)
      funext p
      rcases p with ⟨p,d⟩
      by_cases e : p = j
      · subst p
        cases d <;> simp [patch,hl,hr]
      · simp [patch,e]
    have inside (s : Bank I) (l r : ℕ) :
        Runs c (bank s (patch u j l r)) (bank (g s) (patch u j l r)) (time a n k) := by
      apply hc
      intro i hi
      have ne : i ≠ j := fun eq => (Nat.ne_of_lt hi) (congrArg Fin.val eq)
      simpa only [patch,ne,if_false] using hu i (by omega)
    have h₀ := hc n s u (fun i hi => hu i (by omega))
    have h₁ := sweep_runs j (g s) u n 0 c g (time a n k) inside
    have h₂ := restore_runs j (g^[n] (g s)) u 0 n
    rw [init,zero_add] at h₁
    rw [zero_add,init] at h₂
    have e : (act f)^[budget (a+1) (k+1) n] s = g^[n] (g s) := by
      rw [show budget (a+1) (k+1) n = budget (a+1) k n * (n+1) by
        unfold budget; rw [pow_succ,mul_assoc],Function.iterate_mul,Function.iterate_succ_apply]
    rw [e,time]
    exact .seq h₀ (.seq h₁ h₂)


section Prepare
variable [DecidableEq I] (i : I)

def frame (x y : Word) (n : ℕ) : Bank (Registers I b) :=
  Sum.elim (init i x) (fun p => if p.2 then y else List.replicate n true)

def save : Heads (Registers I b) → Registers I b → Op
  | _, .inl j => if j = i then .pop else .keep
  | h, .inr p => if p.2 then .push ((h (.inl i)).getD false) else .push true

def back : Heads (Registers I b) → Registers I b → Op
  | h, .inl j => if j = i then .push ((h (.inr (0,true))).getD false) else .keep
  | _, .inr p => if p.2 then .pop else .keep

def outCmd : Cmd (Registers I b) := .loop (fun h => (h (.inl i)).isSome) (.step (save i))
def inCmd : Cmd (Registers I b) := .loop (go 0 true) (.step (back i))

theorem save_runs (x y : Word) (n : ℕ) :
    Runs (outCmd i) (frame (b := b) i x y n) (frame i [] (x.reverse ++ y) (n+x.length))
      (2*x.length+1) := by
  induction x generalizing y n with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero,Nat.mul_zero]
    exact .stop (by simp [tops,frame,init])
  | cons a x ih =>
    have e : act (save i) (frame (b := b) i (a::x) y n) = frame i x (a::y) (n+1) := by
      funext j
      rcases j with j|⟨j,d⟩
      · by_cases eq : j = i <;> simp [act,save,frame,init,eq,Op.act]
      · cases d <;> simp [act,save,frame,tops,init,Op.act,List.replicate_succ]
    have h := Runs.step (save i) (frame (b := b) i (a::x) y n)
    rw [e] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega,
      show n+(x.length+1) = n+1+x.length by omega]
    exact .more (by simp [tops,frame,init]) h (ih (a::y) (n+1))

theorem back_runs (x y : Word) (n : ℕ) :
    Runs (inCmd i) (frame (b := b) i x y n) (frame i (y.reverse ++ x) [] n)
      (2*y.length+1) := by
  induction y generalizing x with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop (by simp [tops,frame,go])
  | cons a y ih =>
    have e : act (back i) (frame (b := b) i x (a::y) n) = frame i (a::x) y n := by
      funext j
      rcases j with j|⟨j,d⟩
      · by_cases eq : j = i <;> simp [act,back,frame,tops,init,eq,Op.act]
      · cases d <;> simp [act,back,frame,Op.act]
    have h := Runs.step (back i) (frame (b := b) i x (a::y) n)
    rw [e] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(y.length+1)+1 = 1+1+(2*y.length+1) by omega]
    exact .more (by simp [tops,frame,go]) h (ih (a::x))

def full (n : ℕ) : Counts b := fun p => if p.2 then 0 else n

theorem prepared (w : Word) :
    Runs (.seq (outCmd i) (inCmd i)) (init (Sum.inl i : Registers I b) w)
      (bank (init i w) (full w.length)) (4*w.length+2) := by
  have e : init (Sum.inl i : Registers I b) w = frame i w [] 0 := by
    funext j
    rcases j with j|⟨j,d⟩ <;> simp [init,frame]
  have e' : bank (init i w) (full (b := b) w.length) = frame i w [] w.length := by
    funext j
    rcases j with j|⟨j,d⟩
    · rfl
    · cases d <;> rfl
  have h := save_runs (b := b) i w [] 0
  have g := back_runs (b := b) i [] w.reverse w.length
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,zero_add] at h g
  rw [e,e',show 4*w.length+2 = 2*w.length+1+(2*w.length+1) by omega]
  exact .seq h g
end Prepare


/-- The extra constant on the base loop includes the halt query. -/
theorem polynomial [DecidableEq I] [Fintype I] (i : I) (f : Heads I → I → Op) (a b : ℕ) :
    Poly (fun w : Word => ((act f)^[budget (a+1) b w.length] (init i w)) i) := by
  obtain ⟨c,hc⟩ := tower (b := b) f a b (by omega)
  refine compile (Sum.inl i : Registers I b) (.seq (.seq (outCmd i) (inCmd i)) c) _
    (a+1+4*b+4) (b+1) ?_
  intro w
  have ht := hc w.length (init i w) (full w.length) (fun _ _ => ⟨rfl,rfl⟩)
  refine ⟨_,_,.seq (prepared i w) ht,?_,rfl⟩
  have h := time_le a w.length b
  have large := Nat.pow_le_pow_right (by omega : 0 < w.length + 1) (by omega : b ≤ b+1)
  have length : w.length+1 ≤ (w.length+1)^(b+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < w.length+1) (by omega : 1 ≤ b+1)
  unfold budget at *
  have mul := Nat.mul_le_mul_left (a+1+4*b) large
  rw [add_mul (a+1+4*b) 4]
  omega

variable (M : Machine)
abbrev State (M : Machine) := Fin (M.states+1)
abbrev Tape (M : Machine) := Fin (M.extra+1)
abbrev Sim (M : Machine) := Tape M ⊕ State M

/-- State zero has no marker. Every other state has its own one-bit stack. -/
def mark (q : State M) : Bank (State M) :=
  fun j => if j = q ∧ j ≠ 0 then [true] else []

def config (q : State M) (s : Bank (Tape M)) : Bank (Sim M) :=
  Sum.elim s (mark M q)

def read (h : Heads (State M)) : State M :=
  if e : ∃ j, h j = some true then e.choose else 0

theorem read_mark (q : State M) : read M (tops (mark M q)) = q := by
  unfold read
  split
  · rename_i h
    have e := h.choose_spec
    unfold tops mark at e
    split at e
    · exact (by assumption : h.choose = q ∧ h.choose ≠ 0).1
    · contradiction
  · rename_i h
    by_contra e
    exact h ⟨q,by simp [tops,mark,Ne.symm e]⟩

def replace (q r : State M) (j : State M) : Op :=
  if j = r ∧ j ≠ 0 then if j = q then .keep else .push true else .pop

theorem replace_mark (q r j : State M) : (replace M q r j).act (mark M q j) = mark M r j := by
  unfold replace mark
  split_ifs <;> first | rfl | tauto

def advance (h : Heads (Sim M)) : Sim M → Op :=
  let q := read M (h ∘ Sum.inr)
  match M.step q (h ∘ Sum.inl) with
  | none => fun _ => .keep
  | some (r,f) => Sum.elim f (replace M q r)

theorem advance_config (q : State M) (s : Bank (Tape M)) :
    act (advance M) (config M q s) =
      match M.step q (tops s) with
      | none => config M q s
      | some (r,f) => config M r (fun i => (f i).act (s i)) := by
  have e : (tops (config M q s) ∘ Sum.inr) = tops (mark M q) := rfl
  have e' : (tops (config M q s) ∘ Sum.inl) = tops s := rfl
  unfold act advance
  simp only [e,read_mark,e']
  cases M.step q (tops s) with
  | none => rfl
  | some u =>
    obtain ⟨r,f⟩ := u
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact replace_mark M q r i


theorem correct (k : ℕ) (q : State M) (s : Bank (Tape M)) (w : Word)
    (h : M.run k q s = some w) :
    (act (advance M))^[k] (config M q s) (.inl 0) = w := by
  induction k generalizing q s with
  | zero => contradiction
  | succ k ih =>
    have e := advance_config M q s
    rw [Machine.run] at h
    change (match M.step q (tops s) with
      | none => some (s 0)
      | some (r,f) => M.run k r (fun i => (f i).act (s i))) = some w at h
    split at h
    · rename_i halt
      rw [halt] at e
      rw [Function.iterate_fixed e]
      exact Option.some.inj h
    · rename_i r f step
      rw [step] at e
      rw [Function.iterate_succ_apply,e]
      exact ih r _ h

theorem clocked (a b : ℕ) :
    ∃ f, Poly f ∧ ∀ w y, M.eval (budget (a+1) b w.length) w = some y → f w = y := by
  refine ⟨_,polynomial (Sum.inl 0 : Sim M) (advance M) a b,?_⟩
  intro w y h
  have e : init (Sum.inl 0 : Sim M) w = config M 0 (init 0 w) := by
    funext j
    cases j <;> simp [config,mark,init]
  rw [e]
  exact correct M _ _ _ y h
end Clock

/-- On inputs where the source command terminates within its promised
budget the clocked polynomial-time program returns the specified tape.
On other inputs it still halts, with no output requirement. -/
theorem compilePartial {I : Type} [Fintype I] [DecidableEq I] (i : I) (c : Cmd I) (a b : ℕ) :
    ∃ f, Poly f ∧ ∀ (w : Word) (t : Bank I) (n : ℕ),
      Runs c (init i w) t n → n ≤ budget a b w.length → f w = t i := by
  obtain ⟨f,hf,correct⟩ := Clock.clocked (machine i c) a b
  refine ⟨f,hf,fun w t n h hn => correct w (t i) (machine_correct i c w h ?_)⟩
  unfold budget at *
  rw [Nat.succ_mul]
  exact hn.trans_lt (Nat.lt_add_of_pos_right (by positivity))

end
end Equilibrium.Complexity.Stack
