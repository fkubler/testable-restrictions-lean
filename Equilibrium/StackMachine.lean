import Equilibrium.Stack

/-!
# Compiling structured commands to finite-control binary stack machines

The control labels are lists of residual commands. Only finitely many
such lists are needed. A loop returns to its own test after the body,
and sequence nodes are resolved statically, without machine steps.
The resulting machine takes one transition per charged command step,
plus one query to report halting.
-/

namespace Equilibrium.Complexity.Stack
noncomputable section
open scoped Classical
variable {I : Type}

private abbrev PC (I : Type) := List (Cmd I)

/-- All instruction labels used while executing a command with this
continuation. The continuation itself is supplied by the caller. -/
private def labels : Cmd I → PC I → Finset (PC I)
  | .step f, r => {[Cmd.step f] ++ r}
  | .seq a b, r =>
      insert (.seq a b :: r) (labels a (b :: r) ∪ labels b r)
  | .branch p a b, r =>
      insert (.branch p a b :: r) (labels a r ∪ labels b r)
  | .loop p a, r =>
      insert (.loop p a :: r) (labels a (.loop p a :: r))

private theorem entry (d : Cmd I) (r : PC I) : d :: r ∈ labels d r := by
  cases d <;> simp [labels]

private def tick : Cmd I → PC I → Heads I → PC I × (I → Op)
  | .step f, r, h => (r,f h)
  | .seq a b, r, h => tick a (b :: r) h
  | .branch p a b, r, h => ((if p h then a else b) :: r,fun _ => .keep)
  | .loop p a, r, h => (if p h then a :: .loop p a :: r else r,fun _ => .keep)

/-- Number a finite type with its distinguished element first. -/
private def number {A : Type} [Fintype A] (x : A) :
    A ≃ Fin (Fintype.card A - 1 + 1) :=
  let e : A ≃ Fin (Fintype.card A - 1 + 1) :=
    Fintype.equivFinOfCardEq (by have := Fintype.card_pos_iff.mpr ⟨x⟩; omega)
  e.trans (Equiv.swap (e x) 0)

private theorem number_zero {A : Type} [Fintype A] (x : A) : number x x = 0 := by
  simp [number]

private def control (c : Cmd I) := insert ([] : PC I) (labels c [])

private def stateEquiv (c : Cmd I) :=
  number (⟨[c],Finset.mem_insert_of_mem (entry c [])⟩ : ↥(control c))

private def address (c : Cmd I) (r : PC I) :=
  if h : r ∈ control c then stateEquiv c ⟨r,h⟩ else 0

private theorem start (c : Cmd I) : address c [c] = 0 := by
  have h : [c] ∈ control c := Finset.mem_insert_of_mem (entry c [])
  rw [address,dif_pos h]
  exact number_zero _

private theorem decode (c : Cmd I) (r : PC I) (h : r ∈ control c) :
    ((stateEquiv c).symm (address c r)).val = r := by
  rw [address,dif_pos h,Equiv.symm_apply_apply]

variable [Fintype I] (i : I) (c : Cmd I)

/-- The original model with its start state and input tape both numbered zero. -/
def machine : Machine where
  states := Fintype.card ↥(control c) - 1
  extra := Fintype.card I - 1
  step q h :=
    match ((stateEquiv c).symm q).val with
    | [] => none
    | d :: r =>
      let next := tick d r (h ∘ number i)
      some (address c next.1, next.2 ∘ (number i).symm)

private def run (k : ℕ) (r : PC I) (s : Bank I) :=
  (machine i c).run k (address c r) (s ∘ (number i).symm)

private theorem step_run (d : Cmd I) (r : PC I) (s : Bank I) (k : ℕ)
    (h : d :: r ∈ control c) :
    run i c (k+1) (d :: r) s =
    run i c k (tick d r (tops s)).1 (fun j => ((tick d r (tops s)).2 j).act (s j)) := by
  have e : (fun j => ((s ∘ (number i).symm) j).head?) ∘ number i = tops s := by
    funext j
    simp [tops]
  unfold run
  rw [Machine.run]
  simp only [machine,decode c _ h,e]
  rfl


private theorem seq_run (a b : Cmd I) (r : PC I) (s : Bank I) (k : ℕ)
    (h : .seq a b :: r ∈ control c) (h' : a :: b :: r ∈ control c) :
    run i c k (.seq a b :: r) s = run i c k (a :: b :: r) s := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [step_run i c _ _ _ k h,step_run i c a _ _ k h']
    rfl

/-- Continuation invariant. After n steps the control has returned to
the caller with the new bank. The remaining fuel k can be arbitrary. -/
private theorem simulate {d : Cmd I} {s t : Bank I} {n : ℕ}
    (h : Runs d s t n) (r : PC I) (k : ℕ) (ok : labels d r ⊆ control c) :
    run i c (n+k) (d :: r) s = run i c k r t := by
  induction h generalizing r k with
  | step f s =>
    rw [Nat.add_comm,step_run i c _ _ _ _ (ok (entry _ _))]
    rfl
  | @seq a b s t u n m ha hb ia ib =>
    simp only [labels,Finset.insert_subset_iff,Finset.union_subset_iff] at ok
    rw [Nat.add_assoc,seq_run i c _ _ _ _ _ ok.1 (ok.2.1 (entry _ _)),
      ia _ _ ok.2.1,ib _ _ ok.2.2]
  | yes hp h ih =>
    simp only [labels,Finset.insert_subset_iff,Finset.union_subset_iff] at ok
    rw [Nat.add_assoc,Nat.add_comm 1,step_run i c _ _ _ _ ok.1]
    simp only [tick,hp,if_true,Op.act]
    exact ih _ _ ok.2.1
  | no hp h ih =>
    simp only [labels,Finset.insert_subset_iff,Finset.union_subset_iff] at ok
    rw [Nat.add_assoc,Nat.add_comm 1,step_run i c _ _ _ _ ok.1]
    simp only [tick,hp,Bool.false_eq_true,if_false,Op.act]
    exact ih _ _ ok.2.2
  | stop hp =>
    rw [Nat.add_comm,step_run i c _ _ _ _ (ok (entry _ _))]
    simp only [tick,hp,Bool.false_eq_true,if_false,Op.act]
  | @more p a s t u n m hp ha hl ia il =>
    have sub : labels a (.loop p a :: r) ⊆ control c := by
      rw [labels,Finset.insert_subset_iff] at ok
      exact ok.2
    rw [show 1+n+m+k = n+(m+k)+1 by omega,step_run i c _ _ _ _ (ok (entry _ _))]
    simp only [tick,hp,Bool.false_eq_true,if_true,Op.act]
    rw [ia _ _ sub,il _ _ ok]

private theorem halt (s : Bank I) (k : ℕ) : run i c (k+1) [] s = some (s i) := by
  have hc : [] ∈ control c := Finset.mem_insert_self _ _
  have e : (number i).symm 0 = i := (number i).symm_apply_eq.mpr (number_zero i).symm
  unfold run
  rw [Machine.run]
  simp only [machine,decode c _ hc,Function.comp_apply,e]

variable [DecidableEq I]

/-- Compilation preserves outputs for every fuel bound strictly larger
than the charged running time, including on an empty input word. -/
theorem machine_correct (w : Word) {t : Bank I} {n k : ℕ}
    (h : Runs c (init i w) t n) (fuel : n < k) :
    (machine i c).eval k w = some (t i) := by
  have startBank : init i w ∘ (number i).symm =
      fun j => if j = 0 then w else [] := by
    funext j
    simp [init,Equiv.symm_apply_eq,number_zero]
  have ok : labels c [] ⊆ control c := Finset.subset_insert _ _
  obtain ⟨l,rfl⟩ : ∃ l, k = n+(l+1) := ⟨k-(n+1),by omega⟩
  have e := (simulate i c h [] (l+1) ok).trans (halt i c t l)
  unfold run at e
  rw [start,startBank] at e
  exact e

/-- The extra constant in the polynomial budget pays the final halt query. -/
theorem compile (f : Word → Word) (a b : ℕ)
    (h : ∀ w, ∃ t n, Runs c (init i w) t n ∧ n ≤ budget a b w.length ∧ t i = f w) :
    Poly f := by
  refine .machine (machine i c) (a+1) b ?_
  intro w
  obtain ⟨t,n,trace,ub,out⟩ := h w
  have fuel : n < budget (a+1) b w.length := by
    unfold budget at *
    rw [Nat.succ_mul]
    exact ub.trans_lt (Nat.lt_add_of_pos_right (by positivity))
  exact (machine_correct i c w trace fuel).trans (congrArg some out)

end
end Equilibrium.Complexity.Stack
