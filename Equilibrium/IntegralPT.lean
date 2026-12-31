import Equilibrium.CellPT
import Equilibrium.NatField
import Equilibrium.Loops
import Equilibrium.Strong

/-! Polynomial arithmetic for integral tables. Signed intermediate values are
differences of two naturals written in unary. Only the final nonnegative
fields are converted to binary. -/
namespace Equilibrium.Complexity.Uniform
open MatrixOrder ThreeAgents
variable {X : Type} {x : X → Word} {f g : X → ℚ}

def PZ (x : X → Word) (f : X → ℚ) : Prop :=
  ∃ a b : X → ℕ, PN x a ∧ PN x b ∧ ∀ i, f i = (a i : ℚ) - b i

namespace PZ
theorem ofNat {a : X → ℕ} (h : PN x a) : PZ x (fun i => (a i : ℚ)) :=
  ⟨a,fun _ => 0,h,numPT _ 0,fun _ => by simp⟩

theorem const (x : X → Word) (n : ℕ) : PZ x (fun _ => (n : ℚ)) := ofNat (numPT x n)

theorem one (x : X → Word) : PZ x (fun _ => 1) := by simpa using const x 1

theorem change (h : PZ x f) (e : ∀ i, f i = g i) : PZ x g := funext e ▸ h

theorem add (h : PZ x f) (j : PZ x g) : PZ x (fun i => f i + g i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,r⟩ := j
  refine ⟨_,_,ha.add hc,hb.add hd,fun i => ?_⟩
  dsimp only
  rw [e,r,Nat.cast_add,Nat.cast_add]; ring

theorem sub (h : PZ x f) (j : PZ x g) : PZ x (fun i => f i - g i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,r⟩ := j
  refine ⟨_,_,ha.add hd,hb.add hc,fun i => ?_⟩
  dsimp only
  rw [e,r,Nat.cast_add,Nat.cast_add]; ring

theorem mul (h : PZ x f) (j : PZ x g) : PZ x (fun i => f i * g i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,r⟩ := j
  refine ⟨_,_,(ha.mul hc).add (hb.mul hd),(ha.mul hd).add (hb.mul hc),fun i => ?_⟩
  dsimp only
  rw [e,r]; push_cast; ring

theorem field (h : PZ x f) (pos : ∀ i, 0 ≤ f i) : PT x (fun i => Complexity.field (f i)) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  apply (ha.sub hb).field.changeOut
  intro i
  have p := pos i
  rw [e,sub_nonneg] at p
  have le : b i ≤ a i := by exact_mod_cast p
  rw [Nat.cast_sub le, e]

theorem small {u : X → ℕ} (h : PZ x f) (s : ∀ i, Verifier.Small (u i) (f i)) :
    PT x (fun i => Complexity.field (f i)) := by
  apply h.field
  intro i
  obtain ⟨a,_,_,e⟩ := s i
  rw [e]
  exact_mod_cast Nat.zero_le a
end PZ

theorem fixedPT {A : Type} (l : List A) (f : X → A → Word)
    (h : ∀ a, PT x (fun i => f i a)) : PT x (fun i => chunks l (f i)) := by
  induction l with
  | nil => exact PT.const x []
  | cons a l ih => exact (h a).append ih

theorem vectorPT {A : Type} [Fintype A] (f : X → A → Word)
    (h : ∀ a, PT x (fun i => f i a)) : PT x (fun i => vector (f i)) := by
  simpa only [chunks,List.map_ofFn,Function.comp_def,vector] using
    fixedPT (List.ofFn (Fintype.equivFin A).symm) f h

theorem rowPT {H S : Type} [Fintype H] [Fintype S] (p w : X → S → ℚ) (m : X → H → ℚ)
    (hp : ∀ a, PT x (fun i => field (p i a))) (hw : ∀ a, PT x (fun i => field (w i a)))
    (hm : ∀ a, PT x (fun i => field (m i a))) :
    PT x (fun i => rowWord true (p i) (w i) (m i)) :=
  (vectorPT (fun i a => field (p i a) ++ field (w i a))
    (fun a => (hp a).append (hw a))).append (vectorPT _ hm)

end Equilibrium.Complexity.Uniform
