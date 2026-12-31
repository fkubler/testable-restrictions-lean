import Equilibrium.Cases
import Equilibrium.Encoding

/-! Unconditional size and correctness of the binary lookup reductions. -/
namespace Equilibrium.Complexity
noncomputable section
open Reductions Fintype
open scoped Classical
variable (v c : ℕ)

namespace Four
open D.RankSize D.RankVerifier

theorem projection3 (n : ℕ) :
    ProjectionBound (design n v c) .general
      (4*signedLimit (v+1) (c+1)+3) (magnitude (v+1) (c+1) n) := by
  apply projection (locality n) (faithful n)
  · simpa only [design,Idx,card_fin] using date_count (baseline v c)
  · intro G
    simpa only [design,Idx,card_fin] using input_width G n
end Four

namespace TwoGoods
open ThreeAgents ThreeAgents.Verifier
theorem projection4 (k n : ℕ) :
    ProjectionBound (expanded k n v c) .general
      (v+1+7*(c+1)) ((n+1)*cap (v+1) (c+1) k) := by
  apply projection (expanded_locality k n) (general k n)
  · simpa only [expanded,Idx,card_fin] using (sizes (Idx v) (Idx c) (Fin k)).2.1.le
  · intro G
    simpa only [expanded,Idx,card_fin] using Replication.widths G k n

theorem projection5 (k : ℕ) (eu strict : Bool) :
    ProjectionBound (design k v c) (.separable eu strict)
      (v+1+7*(c+1)) (cap (v+1) (c+1) k) := by
  apply projection (locality k _) (separable k eu strict)
  · simpa only [design,Idx,card_fin] using (sizes (Idx v) (Idx c) (Fin k)).2.1.le
  · intro G
    obtain ⟨p,w,m,_⟩ := widths (fromSAT G) (Fin k) eu
    simp only [Idx,card_fin] at p w m
    exact ⟨p,w,m⟩
end TwoGoods

namespace Multi
open K.More.Encoded

theorem projection6 (k n : ℕ) (eu strict : Bool) :
    ProjectionBound (design k n v c) (.separable eu strict)
      (signedDates (v+1) (c+1)) (signedDigits (v+1) (c+1) k n) := by
  apply projection (locality k n eu strict) (faithful k n eu strict)
  · simpa only [design,Idx,card_fin] using signed_dates (X := Idx v) (C := Idx c)
  · intro G
    obtain ⟨p,w,m,_⟩ := signed_widths G (Fin k) (Fin n) eu
    simp only [Idx,card_fin] at p w m
    exact ⟨p,w,m⟩

end Multi

namespace Hidden
open N.Large

theorem projection9 (k n : ℕ) :
    ProjectionBound (design k n v c) .hidden
      (8*(v+1)+20*(c+1)+8+k) (signedDigits (v+1) (c+1) k n) := by
  apply projection (locality k n) (faithful k n)
  · simpa only [design,Idx,card_fin] using signed_dates (X := Idx v) (C := Idx c) k
  · intro G
    obtain ⟨p,w,_⟩ := Q.input_width G k n
    simp only [Idx,card_fin] at p w
    exact ⟨p,w,fun _ _ => Certificates.Width.zero (by unfold signedDigits; omega)⟩

end Hidden
end
end Equilibrium.Complexity
