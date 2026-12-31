import Equilibrium.Utility

/-!
# Disjunctive linear certificates with rational entries

A finite guess chooses one of two inequalities per row. Scaling the
unknowns and adjoining one homogeneous coordinate turns strict gaps into
gaps of at least one, without guessing a numerical tolerance.
-/

namespace Equilibrium.Certificates

open Finset
variable {R V : Type}

structure LP (I J : Type) where
  A : I → J → ℚ
  b : I → ℚ

def LP.Feasible {I J : Type} [Fintype J] (P : LP I J) : Prop :=
  ∃ x : J → ℝ, ∀ i, (P.b i : ℝ) ≤ ∑ j, (P.A i j : ℝ) * x j

/-- The coefficient of the homogeneous coordinate is the constant term. -/
structure Form (V : Type) where
  c : Option V → ℚ

def Form.value [Fintype V] (f : Form V) (x : V → ℝ) :=
  (f.c none : ℝ) + ∑ j, (f.c (some j) : ℝ) * x j

inductive Mode where
  | weak | strict | equal
  deriving DecidableEq

structure Row (V : Type) where
  left : Form V
  mode : Mode
  right : Form V

abbrev Table (R V : Type) := R → Bool → Row V

def Row.holds [Fintype V] (r : Row V) (x : V → ℝ) :=
  match r.mode with
  | .strict => r.left.value x < r.right.value x
  | .weak => r.left.value x ≤ r.right.value x
  | .equal => r.left.value x = r.right.value x

def Row.reverse (r : Row V) (i : Bool) := r.mode = .equal ∧ i = true

instance (r : Row V) (i : Bool) : Decidable (r.reverse i) := by
  unfold Row.reverse
  infer_instance

def Row.diff (r : Row V) (i : Bool) (v : Option V) :=
  if r.reverse i then r.left.c v - r.right.c v else r.right.c v - r.left.c v

def Row.rhs (r : Row V) : ℚ := if r.mode = .strict then 1 else 0

def compile (A : Table R V) (b : R → Bool) : LP (Option (R × Bool)) (Option V) where
  A idx col := match idx with
    | none => if col.isSome then 0 else 1
    | some (r,i) => (A r (b r)).diff i col
  b idx := match idx with
    | none => 1
    | some (r,_) => (A r (b r)).rhs

variable [Fintype V]

def verifies (A : Table R V) (b : R → Bool) : Prop := (compile A b).Feasible

noncomputable section

def pack (t : ℝ) (x : V → ℝ) : Option V → ℝ
  | none => t
  | some i => t * x i

theorem form_pack (f : Form V) (x : V → ℝ) (t : ℝ) :
    ∑ j, (f.c j : ℝ) * pack t x j = t * f.value x := by
  rw [Fintype.sum_option, Form.value, mul_add, mul_sum]
  congr 1
  · exact mul_comm _ _
  · exact sum_congr rfl fun j _ => by simp only [pack]; ring

theorem matrix_pack (r : Row V) (x : V → ℝ) (t : ℝ) (i : Bool) :
    ∑ j, (r.diff i j : ℝ) * pack t x j =
      if r.reverse i then t * (r.left.value x - r.right.value x)
      else t * (r.right.value x - r.left.value x) := by
  by_cases h : r.reverse i <;>
    simp only [Row.diff, h, if_true, if_false, Rat.cast_sub, sub_mul, sum_sub_distrib,
      form_pack, mul_sub]

theorem feasible_pack (A : Table R V) (b : R → Bool) (t : ℝ) (x : V → ℝ) :
    (∀ i, ((compile A b).b i : ℝ) ≤ ∑ j, ((compile A b).A i j : ℝ) * pack t x j) ↔
      1 ≤ t ∧ ∀ r i, (let l := A r (b r)
        (l.rhs : ℝ) ≤ if l.reverse i then t * (l.left.value x - l.right.value x)
          else t * (l.right.value x - l.left.value x)) := by
  simp only [Option.forall, Prod.forall, compile]
  have first : (∑ j : Option V, ((if j.isSome then 0 else 1 : ℚ) : ℝ) * pack t x j) = t := by
    rw [Fintype.sum_option]
    simp [pack]
  simp only [first, Rat.cast_one, matrix_pack]


variable [Fintype R]

theorem verifies_iff (A : Table R V) (b : R → Bool) :
    verifies A b ↔ ∃ x, ∀ r, (A r (b r)).holds x := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    have ht : 1 ≤ y none := by
      specialize hy none
      rw [Fintype.sum_option] at hy
      simpa [compile] using hy
    have pos : 0 < y none := zero_lt_one.trans_le ht
    let x := fun v => y (some v) / y none
    have he : pack (y none) x = y := by
      funext v
      cases v
      · rfl
      · exact mul_div_cancel₀ _ pos.ne'
    have hh := ((feasible_pack A b (y none) x).mp (by rwa [he])).2
    refine ⟨x, fun r => ?_⟩
    have u := hh r false
    have v := hh r true
    cases e : (A r (b r)).mode <;>
      simp [Row.holds,Row.rhs,Row.reverse,e] at u v ⊢
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u pos)
    · exact sub_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le u) pos.le)
    · exact le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right u pos))
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right v pos))
  · rintro ⟨x,hx⟩
    let gap := fun r => (A r (b r)).right.value x - (A r (b r)).left.value x
    let S := insert (1:ℝ) (univ.image (fun r => 1 / gap r))
    obtain ⟨t,_,h⟩ := S.exists_max_image id (insert_nonempty _ _)
    have ht : 1 ≤ t := h 1 (mem_insert_self _ _)
    have pos := zero_lt_one.trans_le ht
    refine ⟨pack t x,(feasible_pack _ _ _ _).mpr ⟨ht, fun r i => ?_⟩⟩
    have u := hx r
    have bound : 1 / gap r ≤ t := h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ r)))
    cases e : (A r (b r)).mode <;>
      simp [Row.holds,Row.rhs,Row.reverse,e] at u ⊢
    · exact mul_nonneg pos.le (sub_nonneg.mpr u)
    · exact (div_le_iff₀ (show 0 < gap r from sub_pos.mpr u)).mp bound
    · simp [u]

theorem guess_iff (A : Table R V) :
    (∃ b, verifies A b) ↔ ∃ x, ∀ r, (A r false).holds x ∨ (A r true).holds x := by
  simp only [verifies_iff]
  constructor
  · rintro ⟨b,x,hx⟩
    refine ⟨x,fun r => ?_⟩
    have h := hx r
    cases e : b r <;> rw [e] at h <;> first | exact .inl h | exact .inr h
  · rintro ⟨x,hx⟩
    have chooseRow (r : R) : ∃ bit, (A r bit).holds x := by
      rcases hx r with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    choose b hb using chooseRow
    exact ⟨b,x,hb⟩

end
end Equilibrium.Certificates
