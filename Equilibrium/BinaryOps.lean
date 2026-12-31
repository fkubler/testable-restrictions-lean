import Equilibrium.BinaryAdd

/-!
# Multiplication of binary naturals

Scan the two words together, keeping both prefixes and their product.
Each update uses the two new bits, additions, and multiplication by
the constants zero, one and two. The product needs at most the sum of
the prefix lengths.
-/
namespace Equilibrium.Complexity
open BinaryFold
variable {X : Type} {x : X → Word} {m n : X → ℕ}

namespace BinaryProduct

private def state (a b : ℕ) :=
  pair (digits a) (pair (digits b) (digits (a*b)))

private theorem width : Bounded state := by
  intro a b
  have bound := digits_mul a b
  simp only [state,pair,unary,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate]
  omega

private theorem scale (h : BN x n) (p : Bool) : BN x (fun i => n i * p.toNat) := by
  cases p
  · simpa using BN.const x 0
  · simpa using h

private theorem next : Update state := by
  intro Y y a b h p q
  unfold state at h ⊢
  have ha : BN y a := h.left
  have hb : BN y b := h.right.left
  have hp : BN y (fun i => a i * b i) := h.right.right
  have h₁ := ha.twice.add (BN.const y p.toNat)
  have h₂ := hb.twice.add (BN.const y q.toNat)
  have r := ((hp.twice.twice.add (scale ha.twice q)).add (scale hb.twice p)).add
    (BN.const y (p.toNat * q.toNat))
  have prod : BN y (fun i => (2*a i + p.toNat)*(2*b i + q.toNat)) :=
    r.change (by intro i; ring)
  exact h₁.word.both (h₂.word.both prod.word)

theorem product (hm : BN x m) (hn : BN x n) : BN x (fun i => m i * n i) := by
  have h := BinaryFold.fold width next hm hn
  unfold state at h
  exact h.right.right

end BinaryProduct

theorem BN.mul (hm : BN x m) (hn : BN x n) : BN x (fun i => m i * n i) :=
  BinaryProduct.product hm hn

end Equilibrium.Complexity
