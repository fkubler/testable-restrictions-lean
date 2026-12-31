import Equilibrium.Product

/-!
# Iterating a polynomial-time word update on bounded intermediate states

The input contains a unary iteration count followed by an initial word.
One invocation of the update program is followed by a simultaneous drain
of its scratch stacks. Thus consecutive invocations have independent
scratch space. The outer polynomial clock also covers inputs for which
the intermediate word-length promise fails.
-/

namespace Equilibrium.Complexity
namespace Stack.Iter
open Attach
variable {I : Type} [DecidableEq I] [Fintype I] (i : I)

/-- Clear every secondary tape in parallel, retaining the current result. -/
def erase : Cmd I :=
  .loop (fun h => decide (∃ j, j ≠ i ∧ (h j).isSome = true))
    (.step (fun _ j => if j = i then .keep else .pop))

theorem erase_runs (x : Bank I) (N : ℕ) (bound : ∀ j, j ≠ i → (x j).length ≤ N) :
    ∃ r, Runs (erase i) x (init i (x i)) r ∧ r ≤ 2*N+1 := by
  induction N using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases h : ∃ j, j ≠ i ∧ (x j).head?.isSome = true
    · have hp : 0 < N := by
        obtain ⟨j,ne,hj⟩ := h
        have hn := bound j ne
        cases e : x j <;> simp [e] at hn hj
        omega
      let f : Heads I → I → Op := fun _ j => if j = i then .keep else .pop
      have le (j) (ne : j ≠ i) : (act f x j).length ≤ N-1 := by
        simp only [act,f,ne,if_false,Op.act,List.length_tail]
        exact Nat.sub_le_sub_right (bound j ne) _
      obtain ⟨r,rr,hr⟩ := ih (N-1) (by omega) (act f x) le
      rw [show act f x i = x i by simp [act,f,Op.act]] at rr
      exact ⟨_,.more (decide_eq_true h) (.step f x) rr,by omega⟩
    · have e : init i (x i) = x := by
        funext j
        by_cases ne : j = i
        · simp [init,ne]
        · rw [init,if_neg ne]
          cases eq : x j with
          | nil => rfl
          | cons a w => exact (h ⟨j,ne,by simp [eq]⟩).elim
      rw [e]
      exact ⟨1,.stop (decide_eq_false h),by omega⟩

def frame (n : ℕ) (w : Word) : Bank (Tape I) :=
  Sum.elim (init i w) (extra (List.replicate n true) [])

private def dec : Cmd (Tape I) := step i (fun _ _ _ => (.keep,.pop,.keep))

omit [Fintype I] in
private theorem frame_eq (n : ℕ) (w : Word) :
    frame i n w = bank i (init i w) w (List.replicate n true) [] := by
  unfold frame
  rw [merge_bank i]
  simp [init]

omit [Fintype I] in
private theorem setup_runs (n : ℕ) (w : Word) :
    Runs (.seq (saveLeft i) (dec i)) (init (.inl i) (pair (unary n) w))
      (frame i n w) (4*(unary n).length+3+1) := by
  rw [init_bank i w,frame_eq]
  have h := saveLeft_ok i (init i w) (unary n) w
  rw [show (unary n).reverse = false :: List.replicate n true by simp [unary]] at h
  exact .seq h (step_ok i (init i w) w (false :: List.replicate n true) []
    (fun _ _ _ => (.keep,.pop,.keep)))

def body (c : Cmd I) := Cmd.seq (extend Bool (.seq c (erase i))) (dec i)

theorem body_runs {c : Cmd I} {w : Word} {x : Bank I} {r : ℕ}
    (h : Runs c (init i w) x r) (n : ℕ) :
    ∃ d, Runs (body i c) (frame i (n+1) w) (frame i n (x i)) d ∧ d ≤ 3*r+2 := by
  have bound (j) (ne : j ≠ i) : (x j).length ≤ r := by
    simpa [init,ne] using h.length_bound j
  obtain ⟨e,he,le⟩ := erase_runs i x r bound
  have h₀ := (Runs.seq h he).extend_right (extra (List.replicate (n+1) true) [])
  change Runs _ (frame i (n+1) w) (frame i (n+1) (x i)) _ at h₀
  have h₁ : Runs (dec i) (frame i (n+1) (x i)) (frame i n (x i)) 1 := by
    rw [frame_eq,frame_eq,List.replicate_succ]
    exact step_ok i (init i (x i)) (x i) (true :: List.replicate n true) []
      (fun _ _ _ => (.keep,.pop,.keep))
  exact ⟨_,.seq h₀ h₁,by omega⟩


def repeatBody (c : Cmd I) := Cmd.loop (fun h => (h (.inr false)).isSome) (body i c)

theorem repeat_runs (c : Cmd I) (K n : ℕ) (u : ℕ → Word)
    (h : ∀ j < n, ∃ t d, Runs c (init i (u j)) t d ∧ d ≤ K ∧ t i = u (j+1)) :
    ∃ r, Runs (repeatBody i c) (frame i n (u 0)) (frame i 0 (u n)) r ∧
      r ≤ n*(3*K+3)+1 := by
  induction n generalizing u with
  | zero => exact ⟨1,.stop rfl,by simp⟩
  | succ n ih =>
    obtain ⟨x,d,hx,ub,out⟩ := h 0 (Nat.succ_pos _)
    obtain ⟨q,hq,le⟩ := body_runs i hx n
    rw [out] at hq
    obtain ⟨r,hr,lim⟩ := ih (fun j => u (j+1)) (fun j hj => h (j+1) (by omega))
    refine ⟨_,.more ?_ hq hr,?_⟩
    · simp [tops,frame,extra,List.replicate_succ]
    · rw [Nat.succ_mul]
      omega

def command (c : Cmd I) := Cmd.seq (.seq (saveLeft i) (dec i)) (repeatBody i c)

/-- A bound for the complete structured loop. A valid input trajectory
only needs an execution guarantee at its actual intermediate words. -/
theorem valid_run (c : Cmd I) (A B n : ℕ) (u : ℕ → Word)
    (h : ∀ j < n, ∃ t d, Runs c (init i (u j)) t d ∧
      d ≤ budget A B (pair (unary n) (u 0)).length ∧ t i = u (j+1)) :
    ∃ t r, Runs (command i c) (init (.inl i) (pair (unary n) (u 0))) t r ∧
      r ≤ budget (3*A+15) (B+1) (pair (unary n) (u 0)).length ∧ t (.inl i) = u n := by
  let L := (pair (unary n) (u 0)).length
  obtain ⟨r,hr,le⟩ := repeat_runs i c (budget A B L) n u h
  refine ⟨_,_,.seq (setup_runs i n (u 0)) hr,?_,by simp [frame,init]⟩
  change 4*(unary n).length+3+1+r ≤ budget (3*A+15) (B+1) L
  have hn : n+1 ≤ L := by simp [L,pair,unary]
  have big : L+1 ≤ (L+1)^(B+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < L+1) (by omega : 1 ≤ B+1)
  have e : n*budget A B L ≤ A*(L+1)^(B+1) := by
    rw [budget,pow_succ (L+1) B,← mul_assoc A,mul_comm n]
    exact Nat.mul_le_mul_left _ (by omega : n ≤ L+1)
  rw [mul_add,mul_left_comm n 3] at le
  rw [budget,add_mul,mul_assoc 3,show (unary n).length = n+1 by simp [unary]]
  omega

end Stack.Iter

private theorem update_cost {a b d e L k t : ℕ}
    (length : k ≤ budget a b L) (cost : t ≤ budget d e k) :
    t ≤ budget (d*(a+1)^e) (b*e) L := by
  have h : k+1 ≤ (a+1)*(L+1)^b := by
    have hp : 0 < (L+1)^b := by positivity
    unfold budget at length
    rw [Nat.succ_mul]
    omega
  unfold budget at *
  have mul := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h e)
  rw [mul_pow,← pow_mul,← mul_assoc] at mul
  exact cost.trans mul

/-- Bounded iteration on every promised trajectory. The resulting program
is total even if a different input violates the intermediate size bound. -/
theorem Poly.iterate {f : Word → Word} (hf : Poly f) (a b : ℕ) :
    ∃ g, Poly g ∧ ∀ n w,
      (∀ j ≤ n, (f^[j] w).length ≤ budget a b (pair (unary n) w).length) →
      g (pair (unary n) w) = f^[n] w := by
  obtain ⟨I,fi,di,i,c,d,e,hc⟩ := Stack.normalize hf
  letI : Fintype I := fi
  letI : DecidableEq I := di
  let A := d*(a+1)^e
  let B := b*e
  obtain ⟨g,hg,out⟩ := Stack.compilePartial (.inl i) (Stack.Iter.command i c) (3*A+15) (B+1)
  refine ⟨g,hg,fun n w size => ?_⟩
  have step (j : ℕ) (hj : j < n) :
      ∃ t r, Stack.Runs c (Stack.init i (f^[j] w)) t r ∧
        r ≤ budget A B (pair (unary n) w).length ∧ t i = f^[j+1] w := by
    obtain ⟨t,r,run,ub,result⟩ := hc (f^[j] w)
    exact ⟨t,r,run,update_cost (size j hj.le) ub,by rw [Function.iterate_succ_apply',result]⟩
  obtain ⟨t,r,run,ub,result⟩ :=
    Stack.Iter.valid_run i c A B n (fun j => f^[j] w) step
  exact (out _ t r run ub).trans result


variable {X : Type*} {x w : X → Word} {n : X → ℕ}

/-- A polynomial-time initial word and unary count can be supplied by
two other programs on the same input. -/
theorem PT.iterate (initial : PT x w) (count : PN x n) {f : Word → Word} (hf : Poly f)
    (a b : ℕ) (bound : ∀ i j, j ≤ n i →
      (f^[j] (w i)).length ≤ budget a b (pair (unary (n i)) (w i)).length) :
    PT x (fun i => f^[n i] (w i)) := by
  obtain ⟨g,hg,out⟩ := hf.iterate a b
  have hn : PT x (fun i => unary (n i)) := count
  exact (hn.both initial).trans ⟨g,hg,fun i => out _ _ (bound i)⟩

/-- A form for state invariants. The update only has to be correct on
reachable states at times strictly below the iteration count. -/
theorem PT.trajectory {u : X → ℕ → Word} (initial : PT x (fun i => u i 0))
    (count : PN x n)
    (step : PT (fun p : (i : X) × Fin (n i) => u p.1 p.2.val)
      (fun p => u p.1 (p.2.val+1)))
    (a b : ℕ) (bound : ∀ i j, j ≤ n i →
      (u i j).length ≤ budget a b (pair (unary (n i)) (u i 0)).length) :
    PT x (fun i => u i (n i)) := by
  obtain ⟨f,hf,rule⟩ := step
  have e (i : X) (j : ℕ) (hj : j ≤ n i) : f^[j] (u i 0) = u i j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact rule ⟨i,⟨j,hj⟩⟩
  apply PT.changeOut (initial.iterate count hf a b ?_)
  · exact fun i => e i _ le_rfl
  · intro i j hj
    rw [e i j hj]
    exact bound i j hj

end Equilibrium.Complexity
