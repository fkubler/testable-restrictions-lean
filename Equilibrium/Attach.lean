import Equilibrium.StackClock
import Equilibrium.Design

/-! Attach a table to a signed instance on the binary stack machine.
The generator runs on just the two unary dimensions. The two extra
tapes save the original instance and restore the dimensions. -/

namespace Equilibrium.Complexity.Stack
variable {I J : Type}

/-- Commands over I leave all extra tapes untouched, with the same step count. -/
def extend (J : Type) : Cmd I → Cmd (I ⊕ J)
  | .step f => .step (fun h => Sum.elim (f (h ∘ Sum.inl)) (fun _ => .keep))
  | .seq a b => .seq (extend J a) (extend J b)
  | .branch p a b => .branch (fun h => p (h ∘ Sum.inl)) (extend J a) (extend J b)
  | .loop p a => .loop (fun h => p (h ∘ Sum.inl)) (extend J a)

theorem Runs.extend_right {c : Cmd I} {x y : Bank I} {n : ℕ} (h : Runs c x y n)
    (s : Bank J) : Runs (extend J c) (Sum.elim x s) (Sum.elim y s) n := by
  induction h with
  | step f x =>
    have e : act (fun h : Heads (I ⊕ J) => Sum.elim (f (h ∘ Sum.inl)) (fun _ => .keep))
        (Sum.elim x s) = Sum.elim (act f x) s := by
      funext i; cases i <;> rfl
    rw [← e]
    exact .step _ _
  | seq _ _ h g => exact .seq h g
  | yes p _ h => exact .yes p h
  | no p _ h => exact .no p h
  | stop p => exact .stop p
  | more p _ _ h g => exact .more p h g

namespace Attach
variable [DecidableEq I] (i : I) (s : Bank I)

abbrev Tape (I : Type) := I ⊕ Bool

def bank (x y z : Word) : Bank (Tape I)
  | .inl j => if j = i then x else s j
  | .inr false => y
  | .inr true => z

def ops (x y z : Op) : Tape I → Op
  | .inl j => if j = i then x else Op.keep
  | .inr false => y
  | .inr true => z

abbrev Triple := Op × Op × Op
abbrev Action := Option Bool → Option Bool → Option Bool → Triple

def step (f : Action) : Cmd (Tape I) :=
  .step (fun h =>
    let v := f (h (.inl i)) (h (.inr false)) (h (.inr true))
    ops i v.1 v.2.1 v.2.2)

variable (x y z : Word)

theorem step_ok (f : Action) :
    let v := f x.head? y.head? z.head?
    Runs (step i f) (bank i s x y z)
      (bank i s (v.1.act x) (v.2.1.act y) (v.2.2.act z)) 1 := by
  intro v
  let g (h : Heads (Tape I)) :=
    let u := f (h (.inl i)) (h (.inr false)) (h (.inr true))
    ops i u.1 u.2.1 u.2.2
  have e : act g (bank i s x y z) =
      bank i s (v.1.act x) (v.2.1.act y) (v.2.2.act z) := by
    funext j
    rcases j with j|(_|_)
    · by_cases h : j = i <;> simp [act,g,ops,bank,tops,h,Op.act,v]
    · simp [act,g,ops,bank,tops,v]
    · simp [act,g,ops,bank,tops,v]
  rw [← e]
  exact .step _ _

def pred (i : I) (h : Heads (Tape I)) := (h (.inl i)).getD false
def shift : Action := fun b _ _ => (.pop,.push (b.getD false),.push (b.getD false))

def scan := Cmd.seq (.loop (pred i) (step i shift)) (step i shift)
theorem scan_ok (n : ℕ) :
    Runs (scan i) (bank i s (unary n ++ x) y z)
      (bank i s x ((unary n).reverse ++ y) ((unary n).reverse ++ z)) (2*n+2) := by
  have loop (n : ℕ) (y z : Word) :
      Runs (.loop (pred i) (step i shift)) (bank i s (unary n ++ x) y z)
        (bank i s (false::x) (List.replicate n true ++ y) (List.replicate n true ++ z))
        (2*n+1) := by
    induction n generalizing y z with
    | zero => exact .stop (by simp [pred,tops,bank,unary])
    | succ n ih =>
      rw [show unary (n+1) = true :: unary n by simp [unary,List.replicate_succ],
        List.cons_append,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
      have h := ih (true::y) (true::z)
      simp only [List.replicate_add,List.append_assoc,List.replicate_one,
        List.singleton_append] at h ⊢
      exact .more (by simp [pred,tops,bank]) (step_ok i s (true::unary n ++ x) y z shift) h
  simpa only [unary,List.reverse_append,List.reverse_replicate,List.reverse_singleton,
    List.append_assoc,List.singleton_append] using
    Runs.seq (loop n y z) (step_ok i s (false::x) _ _ shift)


def takeInput : Action := fun b _ _ => (.pop,.push (b.getD false),.keep)
def takeRight : Action := fun _ _ b => (.push (b.getD false),.keep,.pop)
def takeLeft : Action := fun _ b _ => (.push (b.getD false),.pop,.push true)
def delim : Action := fun _ _ _ => (.push false,.keep,.keep)
def drain := Cmd.loop (fun h => (h (.inl i)).isSome) (step i takeInput)
def restore := Cmd.loop (fun h => (h (.inr true)).isSome) (step i takeRight)
def prepend := Cmd.loop (fun h => (h (.inr false)).isSome) (step i takeLeft)

theorem drain_ok :
    Runs (drain i) (bank i s x y z) (bank i s [] (x.reverse++y) z) (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact .stop (by simp [tops,bank])
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more (by simp [tops,bank]) (step_ok i s (b::x) y z takeInput) (ih (b::y))

theorem restore_ok :
    Runs (restore i) (bank i s x y z) (bank i s (z.reverse++x) y []) (2*z.length+1) := by
  induction z generalizing x with
  | nil => exact .stop rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(z.length+1)+1 = 1+1+(2*z.length+1) by omega]
    exact .more rfl (step_ok i s x y (b::z) takeRight) (ih (b::x))

theorem prepend_ok :
    Runs (prepend i) (bank i s x y z)
      (bank i s (y.reverse++x) [] (List.replicate y.length true ++ z)) (2*y.length+1) := by
  induction y generalizing x z with
  | nil => exact .stop rfl
  | cons b y ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(y.length+1)+1 = 1+1+(2*y.length+1) by omega]
    have h := ih (b::x) (true::z)
    simp only [List.replicate_add,List.append_assoc,List.replicate_one,
      List.singleton_append]
    exact .more rfl (step_ok i s x (b::y) z takeLeft) h

def finish := Cmd.seq (prepend i) (.seq (step i delim) (restore i))
theorem finish_ok (w : Word) :
    Runs (finish i) (bank i s x w.reverse []) (bank i s (pair w x) [] []) (4*w.length+3) := by
  have h := prepend_ok i s x w.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have g := restore_ok i s (false::(w++x)) [] (List.replicate w.length true)
  simp only [List.reverse_replicate,List.length_replicate] at g
  rw [show 4*w.length+3 = (2*w.length+1)+(1+(2*w.length+1)) by omega]
  unfold pair unary
  rw [List.append_assoc,List.append_assoc,List.singleton_append]
  exact .seq h (.seq (step_ok i s (w++x) [] (List.replicate w.length true) delim) g)

def front := Cmd.seq (scan i) (.seq (scan i) (.seq (drain i) (restore i)))
def sizeWord (v c : ℕ) := unary v ++ unary c

theorem front_ok (v c : ℕ) (u : Word) :
    let w := sizeWord v c ++ u
    Runs (front i) (bank i s w [] []) (bank i s (sizeWord v c) w.reverse [])
      (2*w.length + 2*(sizeWord v c).length+2) := by
  intro w
  have ha := scan_ok i s (unary c ++ u) [] [] v
  have hb := scan_ok i s u (unary v).reverse (unary v).reverse c
  simp only [List.append_nil] at ha
  have hc := drain_ok i s u (sizeWord v c).reverse (sizeWord v c).reverse
  have hd := restore_ok i s [] w.reverse (sizeWord v c).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hd
  rw [show 2*w.length + 2*(sizeWord v c).length+2 =
    (2*v+2)+((2*c+2)+((2*u.length+1)+(2*(sizeWord v c).length+1))) by
      simp [w,sizeWord,unary]; omega]
  simp only [w,sizeWord,List.reverse_append,List.append_assoc] at ha hb hc hd ⊢
  exact .seq ha (.seq hb (.seq hc hd))


def extra (y z : Word) : Bank Bool := fun b => if b then z else y

theorem merge_bank : Sum.elim s (extra y z) = bank i s (s i) y z := by
  funext j
  rcases j with j|(_|_)
  · by_cases h : j = i <;> simp [bank,h]
  · rfl
  · rfl

theorem init_bank (w : Word) :
    init (Sum.inl i : Tape I) w = bank i (init i x) w [] [] := by
  funext j
  rcases j with j|(_|_)
  · by_cases h : j = i <;> simp [bank,init,h]
  · simp [bank,init]
  · simp [bank,init]

/-- Sequence the dimension parser, arbitrary table generator and output packaging.
The table is kept in place while the word and its length are prepended. -/
def attach (g : Cmd I) := Cmd.seq (front i) (.seq (extend Bool g) (finish i))

theorem attach_ok {g : Cmd I} {v c n : ℕ} (u : Word) {r : Bank I}
    (h : Runs g (init i (sizeWord v c)) r n) :
    let w := sizeWord v c ++ u
    Runs (attach i g) (init (.inl i) w) (bank i r (pair w (r i)) [] [])
      (2*w.length + 2*(sizeWord v c).length+2+(n+(4*w.length+3))) := by
  intro w
  have mid := h.extend_right (extra w.reverse [])
  rw [merge_bank i,merge_bank i,show init i (sizeWord v c) i = sizeWord v c by simp [init]] at mid
  rw [init_bank i (sizeWord v c)]
  exact .seq (front_ok i _ v c u) (.seq mid (finish_ok i r (r i) w))

private theorem total_cost {a b k n m : ℕ} (h : m ≤ n) (p : k ≤ budget a b m) :
    2*n + 2*m+2 + (k+(4*n+3)) ≤ budget (a+8) (b+1) n := by
  have e : (m+1)^b ≤ (n+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega : m+1 ≤ n+1) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have g : n+1 ≤ (n+1)^(b+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : 1 ≤ b+1)
  unfold budget at *
  have := Nat.mul_le_mul_left a e
  rw [add_mul]
  omega

variable {H S : Type} [Fintype H] [Fintype S] (d : Family H S) (a : Model)

/-- This condition concerns dimension inputs only. The command can use
arbitrary scratch tapes and their final contents need not be empty. -/
def Generates (g : Cmd I) (A B : ℕ) :=
  ∀ v c, ∃ r n, Runs g (init i (sizeWord v c)) r n ∧
    n ≤ budget A B (sizeWord v c).length ∧ r i = ((d v c).lookup a).code

theorem valid_run {g : Cmd I} {A B : ℕ} (hg : Generates i d a g A B)
    {v c : ℕ} (G : Form v c) :
    ∃ r n, Runs (attach i g) (init (.inl i) (satWord G)) r n ∧
      n ≤ budget (A+8) (B+1) (satWord G).length ∧
      r (.inl i) = pair (satWord G) ((d v c).lookup a).code := by
  obtain ⟨r,n,run,cost,eq⟩ := hg v c
  let u := (List.ofFn fun j =>
    literalWord (G j .a) ++ literalWord (G j .b) ++ literalWord (G j .c)).flatten
  have le : (sizeWord v c).length ≤ (satWord G).length := by
    change (sizeWord v c).length ≤ (sizeWord v c ++ u).length
    simp
  refine ⟨_,_,attach_ok i u run,total_cost le cost,?_⟩
  simp only [bank,if_pos rfl,eq]
  rfl


/-- A structured table generator on dimension words suffices for Prepare.
The polynomial clock handles every malformed input as well. -/
theorem prepare [Fintype I] {g : Cmd I} {A B : ℕ} (hg : Generates i d a g A B) :
    Prepare d a := by
  obtain ⟨f,hf,out⟩ := compilePartial (.inl i) (attach i g) (A+8) (B+1)
  refine ⟨f,hf,?_⟩
  intro v c G
  obtain ⟨r,n,run,cost,eq⟩ := valid_run i d a hg G
  exact (out _ r n run cost).trans eq

noncomputable section
variable (M : Machine)

def active (h : Heads (Clock.Sim M)) : Bool :=
  (M.step (Clock.read M (h ∘ Sum.inr)) (h ∘ Sum.inl)).isSome

def simulate := Cmd.loop (active M) (.step (Clock.advance M))

/-- A terminating machine can also serve as the generator. Each nonhalting
transition costs a loop test and one simulated step. -/
theorem simulated {k : ℕ} {q : Clock.State M} {s : Bank (Clock.Tape M)} {y : Word}
    (h : M.run k q s = some y) :
    ∃ r n, Runs (simulate M) (Clock.config M q s) r n ∧ n ≤ 2*k ∧ r (.inl 0) = y := by
  induction k generalizing q s with
  | zero => contradiction
  | succ k ih =>
    have guard : active M (tops (Clock.config M q s)) = (M.step q (tops s)).isSome := by
      change (M.step (Clock.read M (tops (Clock.mark M q))) (tops s)).isSome = _
      rw [Clock.read_mark]
    rw [Machine.run] at h
    change (match M.step q (tops s) with
      | none => some (s 0)
      | some (r,f) => M.run k r (fun i => (f i).act (s i))) = some y at h
    split at h
    · rename_i e
      rw [e] at guard
      exact ⟨_,1,.stop guard,by omega,Option.some.inj h⟩
    · rename_i r f e
      have step := Clock.advance_config M q s
      rw [e] at guard step
      obtain ⟨u,n,run,le,eq⟩ := ih h
      refine ⟨u,1+1+n,.more guard ?_ run,by omega,eq⟩
      dsimp only at step
      exact step ▸ Runs.step (Clock.advance M) (Clock.config M q s)

theorem prepare_machine (A B : ℕ) (h : ∀ v c,
    M.eval (budget A B (sizeWord v c).length) (sizeWord v c) =
      some ((d v c).lookup a).code) : Prepare d a := by
  apply prepare (Sum.inl 0 : Clock.Sim M) d a (g:=simulate M) (A:=2*A) (B:=B)
  intro v c
  have e : init (Sum.inl 0 : Clock.Sim M) (sizeWord v c) =
      Clock.config M 0 (init 0 (sizeWord v c)) := by
    funext j
    cases j <;> simp [Clock.config,Clock.mark,init]
  rw [e]
  simpa only [budget,mul_assoc] using simulated M (h v c)

end
end Attach
end Equilibrium.Complexity.Stack
