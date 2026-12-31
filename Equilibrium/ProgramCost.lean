import Equilibrium.Complexity

/-!
# Time and output bounds for sequential binary-stack programs

A trace records the first halting time of each stage. One step is one
query to the transition table, including the final halt query. Between
stages the output stack of the preceding machine becomes stack zero of
the next one. Each stage adds at most one output bit per step.
-/
namespace Equilibrium.Complexity

theorem Op.length_act (a : Op) (w : Word) : (a.act w).length ≤ w.length + 1 := by
  cases a <;> simp [act]
  omega

namespace Machine
variable {M : Machine} {k l n : ℕ} {x y z : Word}
    {q : Fin (M.states + 1)} {σ : Fin (M.extra + 1) → Word}

theorem run_mono (h : M.run k q σ = some y) (le : k ≤ l) :
    M.run l q σ = some y := by
  induction k generalizing q σ l with
  | zero => simp [run] at h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [run] at h ⊢
      split at h
      · exact h
      · exact ih h (by omega)

theorem eval_mono (h : M.eval k x = some y) (le : k ≤ l) :
    M.eval l x = some y := run_mono h le

theorem run_length (h : M.run k q σ = some y) (hs : (σ 0).length ≤ n) :
    y.length < n + k := by
  induction k generalizing q σ n with
  | zero => simp [run] at h
  | succ k ih =>
    simp only [run] at h
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      omega
    · rename_i r a _
      have ub := (a 0).length_act (σ 0)
      have ht := ih (n:=n+1) h (by exact ub.trans (Nat.add_le_add_right hs 1))
      omega

theorem eval_length (h : M.eval k x = some y) : y.length < x.length + k :=
  run_length h (by simp)

def HaltsAt (M : Machine) (x y : Word) (t : ℕ) : Prop :=
  M.eval t x = some y ∧ ∀ j, j < t → M.eval j x = none

theorem first_halt (h : M.eval k x = some y) : ∃ t, t ≤ k ∧ M.HaltsAt x y t := by
  have hex : ∃ t, M.eval t x = some y := ⟨k,h⟩
  have hle := Nat.find_min' hex h
  refine ⟨Nat.find hex,hle,Nat.find_spec hex,?_⟩
  intro j hj
  cases e : M.eval j x with
  | none => rfl
  | some z =>
    have eq := Option.some.inj ((eval_mono e (hj.le.trans hle)).symm.trans h)
    subst z
    exact False.elim (Nat.find_min hex hj e)

theorem HaltsAt.unique (h : M.HaltsAt x y k) (g : M.HaltsAt x z l) :
    y = z ∧ k = l := by
  rcases lt_trichotomy k l with a|rfl|a
  · have := (g.2 _ a).symm.trans h.1
    contradiction
  · exact ⟨Option.some.inj (h.1.symm.trans g.1),rfl⟩
  · have := (h.2 _ a).symm.trans g.1
    contradiction

end Machine

abbrev Program := List Machine

namespace Program

/-- A consecutive list of machines with one exact time per stage. -/
inductive Trace : Program → Word → Word → List ℕ → Prop
  | nil (x : Word) : Trace [] x x []
  | cons {M : Machine} {x y z : Word} {k : ℕ} {p : Program} {s : List ℕ}
      (h : M.HaltsAt x y k) (g : Trace p y z s) : Trace (M :: p) x z (k :: s)

namespace Trace
variable {p q : Program} {x y z : Word} {s t : List ℕ}

theorem append (h : Trace p x y s) (g : Trace q y z t) :
    Trace (p ++ q) x z (s ++ t) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem unique (h : Trace p x y s) (g : Trace p x z t) : y = z ∧ s = t := by
  induction h generalizing z t with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    cases g with
    | cons h' g =>
      obtain ⟨rfl,rfl⟩ := h.unique h'
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem length (h : Trace p x y s) : s.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem output_length (h : Trace p x y s) : y.length ≤ x.length + s.sum := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    have lt := Machine.eval_length h.1
    rw [List.sum_cons]
    omega

end Trace
end Program

/-- The extra 1 accommodates an empty input or a constant-time stage. -/
theorem budget_grow {m n c k : ℕ} (h : m ≤ n + budget c k n) :
    m + 1 ≤ budget (c+1) (k+1) n := by
  unfold budget at *
  have e : (n+1)^k ≤ (n+1)^(k+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have f : n+1 ≤ (n+1)^(k+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : 1 ≤ k+1)
  have u := Nat.mul_le_mul_left c e
  rw [add_mul,one_mul]
  omega

/-- Two consecutive time bounds, including the length increase of the first output. -/
theorem budget_seq {m n c k : ℕ} (h : m ≤ n + budget c k n) (d l : ℕ) :
    budget c k n + budget d l m ≤ budget (c+d*(c+1)^l) (k+(k+1)*l) n := by
  have a := budget_grow h
  have up (j : ℕ) (hj : j ≤ k+(k+1)*l) : (n+1)^j ≤ (n+1)^(k+(k+1)*l) :=
    Nat.pow_le_pow_right (by omega) hj
  unfold budget at *
  calc
    _ ≤ c*(n+1)^k + d*((c+1)*(n+1)^(k+1))^l :=
      Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.pow_le_pow_left a l)) _
    _ = c*(n+1)^k + d*(c+1)^l*(n+1)^((k+1)*l) := by
      rw [mul_pow,← pow_mul,← mul_assoc]
    _ ≤ c*(n+1)^(k+(k+1)*l) + d*(c+1)^l*(n+1)^(k+(k+1)*l) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (up _ (by omega)))
        (Nat.mul_le_mul_left _ (up _ (by omega)))
    _ = _ := (add_mul _ _ _).symm

namespace Poly

variable {f : Word → Word}

/-- A fixed list of concrete machines works on every word. Summing
the exact halting times over its stages gives a polynomial bound. -/
theorem trace (hf : Poly f) :
    ∃ (p : Program) (c k : ℕ), ∀ x, ∃ t,
      Program.Trace p x (f x) t ∧ t.sum ≤ budget c k x.length := by
  induction hf with
  | machine M c k h =>
    refine ⟨[M],c,k,?_⟩
    intro x
    obtain ⟨t,ht,hm⟩ := Machine.first_halt (h x)
    exact ⟨[t],.cons hm (.nil _),by simpa using ht⟩
  | @seq f g _ _ hf hg =>
    obtain ⟨p,c,k,ep⟩ := hf
    obtain ⟨q,d,l,eq⟩ := hg
    refine ⟨p ++ q,c+d*(c+1)^l,k+(k+1)*l,?_⟩
    intro x
    obtain ⟨s,hs,us⟩ := ep x
    obtain ⟨t,ht,ut⟩ := eq (f x)
    have hlen := hs.output_length.trans (Nat.add_le_add_left us _)
    refine ⟨s ++ t,hs.append ht,?_⟩
    rw [List.sum_append]
    exact (Nat.add_le_add us ut).trans (budget_seq hlen d l)

/-- In particular, output lengths of all composite programs are polynomial. -/
theorem output_length (hf : Poly f) :
    ∃ c k, ∀ x, (f x).length ≤ budget c k x.length := by
  obtain ⟨_,c,k,exec⟩ := hf.trace
  refine ⟨c+1,k+1,?_⟩
  intro x
  obtain ⟨_,h,ht⟩ := exec x
  exact Nat.le_of_succ_le (budget_grow (h.output_length.trans (Nat.add_le_add_left ht _)))

end Poly

universe u v
variable {X : Type u} {Y : Type v}

theorem Computes.output_length {p : X → Word} {q : Y → Word} {r : X → Y}
    (h : Computes p q r) : ∃ c k, ∀ x, (q (r x)).length ≤ budget c k (p x).length := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨c,k,hk⟩ := hf.output_length
  refine ⟨c,k,?_⟩
  intro x
  rw [← he]
  exact hk _

theorem pair_budget {x z : Word} {c k : ℕ} (h : z.length ≤ budget c k x.length) :
    (pair x z).length ≤ x.length + budget (c+1) (k+1) x.length := by
  have h' := budget_grow (Nat.add_le_add_left h x.length)
  simp only [pair,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

/-- Verifier time in the length of the instance alone, uniformly over all
guesses of permitted length. Every such guess has a terminating trace. -/
theorem InNP.verifier_time {P : Language X} (h : InNP P) :
    ∃ (c k d l : ℕ) (p : Program),
      (∀ x, P.yes x ↔ ∃ z t, z.length ≤ budget c k (P.code x).length ∧
        Program.Trace p (pair (P.code x) z) [true] t) ∧
      ∀ x z, z.length ≤ budget c k (P.code x).length →
        ∃ y t, Program.Trace p (pair (P.code x) z) y t ∧
          t.sum ≤ budget d l (P.code x).length := by
  obtain ⟨c,k,f,hf,ok⟩ := h
  obtain ⟨p,d,l,exec⟩ := hf.trace
  refine ⟨c,k,(c+1)+d*((c+1)+1)^l,(k+1)+((k+1)+1)*l,p,?_,?_⟩
  · intro x
    rw [ok]
    constructor
    · rintro ⟨z,hz,eq⟩
      obtain ⟨t,run,_⟩ := exec (pair (P.code x) z)
      rw [eq] at run
      exact ⟨z,t,hz,run⟩
    · rintro ⟨z,t,hz,run⟩
      obtain ⟨_,r,_⟩ := exec (pair (P.code x) z)
      exact ⟨z,hz,(r.unique run).1⟩
  · intro x z hz
    obtain ⟨t,run,ht⟩ := exec (pair (P.code x) z)
    refine ⟨_,t,run,?_⟩
    exact ht.trans ((Nat.le_add_left _ _).trans (budget_seq (pair_budget hz) d l))

end Equilibrium.Complexity
