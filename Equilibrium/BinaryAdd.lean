import Equilibrium.BinaryFold

/-!
# Addition, comparison and subtraction on binary words

For subtraction store both comparisons, the truncated difference, and
its truncated predecessor. These four values suffice to update the result
using only doubling, increment and selection as the next two bits arrive.
-/

namespace Equilibrium.Complexity
open BinaryFold
variable {X : Type} {x : X → Word} {m n : X → ℕ}

theorem BN.add (hm : BN x m) (hn : BN x n) : BN x (fun i => m i + n i) := by
  refine BinaryFold.fold (f := fun a b => digits (a+b)) ?_ ?_ hm hn
  · intro a b
    have := digits_add a b
    dsimp only; omega
  · intro Y y a b h p q
    have z : BN y (fun i => a i + b i) := h
    cases p <;> cases q
    · exact z.twice.change (n := fun i => 2*a i + 0 + (2*b i + 0)) (fun i => by dsimp only; omega)
    · exact z.twice.succ.change (n := fun i => 2*a i + 0 + (2*b i + 1)) (fun i => by dsimp only; omega)
    · exact z.twice.succ.change (n := fun i => 2*a i + 1 + (2*b i + 0)) (fun i => by dsimp only; omega)
    · exact z.twice.succ.succ.change (n := fun i => 2*a i + 1 + (2*b i + 1)) (fun i => by dsimp only; omega)

namespace BinaryDiff

private def pack (l g : Bool) (z p : ℕ) :=
  pair [l] (pair [g] (pair (digits z) (digits p)))

private def state (a b : ℕ) :=
  pack (decide (a ≤ b)) (decide (b ≤ a)) (a-b) (a-b-1)

private theorem eq_pack {l g l' g' : Bool} {z p z' p' : ℕ}
    (hl : (l = true ↔ l' = true)) (hg : (g = true ↔ g' = true))
    (hz : z = z') (hp : p = p') : pack l g z p = pack l' g' z' p' := by
  rw [Bool.eq_iff_iff.mpr hl,Bool.eq_iff_iff.mpr hg,hz,hp]

private theorem packPT {l g : X → Bool} {z p : X → ℕ}
    (hl : PB x l) (hg : PB x g) (hz : BN x z) (hp : BN x p) :
    PT x (fun i => pack (l i) (g i) (z i) (p i)) :=
  PT.both hl (PT.both hg (hz.word.both hp.word))

private theorem flip {l : X → Bool} (hl : PB x l) : PB x (fun i => !(l i)) := by
  refine (hl.choose (PT.const x [false]) (PT.const x [true])).changeOut ?_
  intro i
  cases e : l i <;> simp [e]

private theorem width : Bounded state := by
  intro a b
  have ha := digits_mono (Nat.sub_le a b)
  have hb := digits_mono ((Nat.sub_le (a-b) 1).trans (Nat.sub_le a b))
  simp only [state,pack,pair,unary,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate]
  omega

private theorem next : Update state := by
  intro Y y a b h p q
  unfold state pack at h
  have l : PB y (fun i => decide (a i ≤ b i)) := h.left
  have g : PB y (fun i => decide (b i ≤ a i)) := h.right.left
  have z : BN y (fun i => a i - b i) := h.right.right.left
  have d : BN y (fun i => a i - b i - 1) := h.right.right.right
  have less := BN.choose l (BN.const y 0) d.twice.succ
  have more := BN.choose g z.twice.succ (BN.const y 0)
  cases p <;> cases q
  case' false.false => apply (packPT l g z.twice less).changeOut
  case' false.true => apply (packPT l (flip l) less d.twice).changeOut
  case' true.false => apply (packPT (flip g) g more z.twice).changeOut
  case' true.true => apply (packPT l g z.twice less).changeOut
  all_goals
    intro i
    dsimp only [state,Bool.toNat_true,Bool.toNat_false]
    apply eq_pack
    all_goals try simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    all_goals try split_ifs
    all_goals omega

theorem computed (hm : BN x m) (hn : BN x n) :
    PB x (fun i => decide (m i ≤ n i)) ∧ BN x (fun i => m i - n i) := by
  have h := BinaryFold.fold width next hm hn
  unfold state pack at h
  exact ⟨h.left,h.right.right.left⟩

end BinaryDiff

theorem BN.le (hm : BN x m) (hn : BN x n) : PB x (fun i => decide (m i ≤ n i)) :=
  (BinaryDiff.computed hm hn).1

theorem BN.sub (hm : BN x m) (hn : BN x n) : BN x (fun i => m i - n i) :=
  (BinaryDiff.computed hm hn).2

end Equilibrium.Complexity
