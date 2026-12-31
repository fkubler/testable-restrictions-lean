import Equilibrium.Projections
import Equilibrium.PairPrices
import Equilibrium.PairWitness
import Equilibrium.PairExtract
import Equilibrium.PairSizes

/-!
# Restricted markets and strong hardness

The strongly bounded subproblems require positive integral data bounded
by an explicit polynomial of the number of dates. Their encoding is
inherited from the full market. A reduction into such a subproblem has
the same binary output as its unrestricted counterpart.
-/
namespace Equilibrium.Complexity
noncomputable section
open Reductions ThreeAgents Fintype
open scoped Classical

variable {H S : Type} [Fintype H] [Fintype S] [Nonempty S]

def restricted (a : Model) (r : Sample H S → Prop) : Language {x // r x} :=
  ⟨fun x => Sample.code a x.val,fun x => yes x.val a⟩

theorem on_subset {a : Model} {D : Family H S} (hl : LocalFamily D a) (hf : Faithful D a)
    (r : Sample H S → Prop) (into : ∀ v c G, r ((D v c).sample G))
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare D a) (write : Compiler H S a) : Complete (restricted a r) := by
  apply complete_of satHard
  · obtain ⟨f,hf',ef⟩ := build
    obtain ⟨g,hg,eg⟩ := read
    refine ⟨fun x => ⟨(D x.v x.c).sample x.G,into _ _ x.G⟩,⟨g ∘ f,.seq hf' hg,?_⟩,
      fun x => hf _ _ x.G⟩
    intro x
    change g (f (satWord x.G)) = Sample.code a ((D x.v x.c).sample x.G)
    rw [ef,eg,Design.read _ (hl _ _)]
  · obtain ⟨b,k,f,hf',e⟩ := inNP a lp write
    exact ⟨b,k,f,hf',fun x => e x.val⟩

def UnitMarket (x : Sample H S) := (∀ t i, 0 < x.w t i) ∧ ∀ h t, x.m h t = 1

namespace Four
open D.Replication
theorem restricted3 (n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design n) .general) (write : Compiler Bool (Goods n) .general) :
    Complete (restricted .general (UnitMarket (H := Bool) (S := Goods n))) :=
  on_subset (locality n) (faithful n) _ (fun _ _ G =>
    ⟨(D.RankVerifier.synthesize G n).hw,fun _ _ => rfl⟩) satHard lp read build write
end Four

namespace Strong
open Verifier Verifier.Replication TwoGoods
variable {X C : Type} [Fintype X] [Fintype C]
abbrev amount (k n t : ℕ) := (n+1)*cap t t k

def Integral (k n : ℕ) (x : Sample H S) :=
  ∀ t i h, Small (amount k n (card x.T)) (x.p t i) ∧
    Small (amount k n (card x.T)) (x.w t i) ∧ Small (amount k n (card x.T)) (x.m h t)

def Low (k n : ℕ) (x : Sample (Agents k) (Goods n)) :=
  Integral k n x ∧ ∀ t, (x.p t none = 1 ∨ x.p t none = 2) ∧ ∀ i, x.p t (some i) = 1

def High (k : ℕ) (x : Sample (Agents k) Bool) :=
  Integral k 0 x ∧ ∀ t, (x.p t false = 2 ∨ x.p t false = 10) ∧ x.p t true = 1

private theorem widen {u v : ℕ} {q : ℚ} (h : Small u q) (e : u ≤ v) : Small v q := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨i,hi,hu.trans e,eq⟩

private theorem cap_le (X C : Type) [Fintype X] [Fintype C] (k : ℕ) :
    cap (card X) (card C) k ≤ cap (card (Date X C)) (card (Date X C)) k := by
  rw [(sizes X C (Fin k)).2.1]
  unfold cap
  gcongr <;> omega

theorem high_data (k v c : ℕ) (G : Form v c) : High k ((design k v c).sample G) := by
  constructor
  · intro t i h
    obtain ⟨a,b,e⟩ := data (fromSAT G) (Fin k) t i h
    have le := cap_le (Idx v) (Idx c) k
    simp only [card_fin k] at a b e
    unfold amount
    rw [Nat.zero_add,one_mul]
    have ha := widen a le
    have hb := widen b le
    have he := widen e le
    exact ⟨ha,hb,he⟩
  · intro t
    change (price t false = 2 ∨ price t false = 10) ∧ price t true = 1
    cases e : cl t <;> simp [price,e]

theorem strong5 (k : ℕ) (eu strict : Bool)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design k) (.separable eu strict))
    (write : Compiler (Agents k) Bool (.separable eu strict)) :
    Complete (restricted (.separable eu strict) (High k)) :=
  on_subset (locality k _) (separable k eu strict) _ (high_data k) satHard lp read build write

def lowDesign (k n : ℕ) : Family (Agents k) (Goods n) := fun v c =>
  { D := Date (Idx v) (Idx c)
    query := query
    T := fun _ => Date (Idx v) (Idx c)
    idx := fun _ => Equiv.refl _
    p := fun _ => prices n PairPrices.price
    w := fun G => supplies n (PairPrices.stock (fromSAT G) (Fin k))
    m := fun G => incomes n (PairPrices.money (fromSAT G) (Fin k))
    hp := fun _ => positive_prices n PairPrices.price_pos }

theorem signed_low (G : Signed X C) [Nonempty (Date X C)] (k n : ℕ) :
    Selection.ThreeSAT G ↔ Certificates.General (prices n PairPrices.price)
      (supplies n (PairPrices.stock (fromSAT G) (Fin k)))
      (incomes n (PairPrices.money (fromSAT G) (Fin k)))
      (positive_prices n PairPrices.price_pos) := by
  rw [general_replication,convert_iff]
  exact ⟨PairPrices.realize _ _,PairPrices.recover _ _⟩

theorem faithful (k n : ℕ) : Faithful (lowDesign k n) .general :=
  fun _ _ G => signed_low G k n


private theorem low_eq (k n : ℕ) (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    let w := fun F => supplies n (PairPrices.stock (fromSAT F) (Fin k)) t
    let m := fun F a => incomes n (PairPrices.money (fromSAT F) (Fin k)) a t
    w G = w G' ∧ m G = m G' := by
  obtain ⟨hl,hm⟩ := slots t G G' h
  have he : basic (fromSAT G) t = basic (fromSAT G') t := by
    funext a
    unfold basic
    rw [hl]
  have hp : PairPrices.pay (fromSAT G) t = PairPrices.pay (fromSAT G') t := by
    funext a
    unfold PairPrices.pay
    rw [hl]
  have hw : PairPrices.stock (fromSAT G) (Fin k) t = PairPrices.stock (fromSAT G') (Fin k) t := by
    funext i
    simp only [PairPrices.stock,PairPrices.second,Verifier.first,he,hp]
  constructor
  · funext i
    cases i <;> simp only [supplies,hw]
  · funext i
    cases i <;> simp only [incomes,PairPrices.money,hm,hp]

theorem low_local (k n : ℕ) : LocalFamily (lowDesign k n) .general := by
  intro v c t G G' h
  obtain ⟨hw,hm⟩ := low_eq k n t G G' h
  exact congrArg₂ (rowWord true (prices n PairPrices.price t)) hw hm

theorem low_data (k n v c : ℕ) (G : Form v c) : Low k n ((lowDesign k n v c).sample G) := by
  constructor
  · intro t i h
    obtain ⟨a,b,e⟩ := PairPrices.replicated_data (fromSAT G) (Fin k) n t i h
    have le := Nat.mul_le_mul_left (n+1) (cap_le (Idx v) (Idx c) k)
    simp only [card_fin k] at a b e
    have ha := widen a le
    have hb := widen b le
    have he := widen e le
    exact ⟨ha,hb,he⟩
  · exact fun t => ⟨PairPrices.restricted_price n t none,fun _ => rfl⟩

theorem projection4Low (v c k n : ℕ) :
    ProjectionBound (lowDesign k n v c) .general
      (v+1+7*(c+1)) ((n+1)*cap (v+1) (c+1) k) := by
  apply projection (low_local k n) (faithful k n)
  · simpa only [lowDesign,Idx,card_fin] using (sizes (Idx v) (Idx c) (Fin k)).2.1.le
  · intro G
    simpa only [lowDesign,Idx,card_fin] using PairPrices.replicated_widths (fromSAT G) (Fin k) n

theorem strong4 (k n : ℕ)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (lowDesign k n) .general)
    (write : Compiler (Agents k) (Goods n) .general) :
    Complete (restricted .general (Low k n)) :=
  on_subset (low_local k n) (faithful k n) _ (low_data k n) satHard lp read build write

end Strong


namespace Multi
theorem unit (n v c : ℕ) (G : Form v c) : UnitMarket ((design 0 n v c).sample G) := by
  refine ⟨K.More.Encoded.supplies_pos (Reduction.mono G) (Fin 0),?_⟩
  rintro (a|a) t
  · rfl
  · exact Fin.elim0 a

theorem restricted6 (n : ℕ) (eu strict : Bool)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design 0 n) (.separable eu strict))
    (write : Compiler (Bool ⊕ Fin 0) (Pos ⊕ Fin n) (.separable eu strict)) :
    Complete (restricted (.separable eu strict)
      (UnitMarket (H := Bool ⊕ Fin 0) (S := Pos ⊕ Fin n))) :=
  on_subset (locality 0 n eu strict) (faithful 0 n eu strict) _ (unit n)
    satHard lp read build write
end Multi

namespace Hidden
open N.Large
open Certificates (reals)

/-- Each price pair is strictly ordered, with the opposite quantity order. -/
def Inverse (x : Sample H S) :=
  (∀ t i, 0 < reals x.w t i) ∧ ∀ t i j, i ≠ j →
    (reals x.p t i < reals x.p t j ∧ reals x.w t j < reals x.w t i) ∨
    (reals x.p t j < reals x.p t i ∧ reals x.w t i < reals x.w t j)

theorem inverse (k n v c : ℕ) (G : Form v c) : Inverse ((design k n v c).sample G) := by
  have hn : (0 : ℝ) < card (States n) := by exact_mod_cast (card_pos (α := States n))
  let p := Q.price (Reduction.mono G) k n
  let w := Q.supply (Reduction.mono G) k n
  constructor
  · intro t i
    change 0 < reals w t i
    unfold w
    rw [Q.cast_supply]
    exact (N.Large.positive _ _ _ _ _).2
  · intro t i j e
    change (reals p t i < reals p t j ∧ reals w t j < reals w t i) ∨
      (reals p t j < reals p t i ∧ reals w t i < reals w t j)
    simp only [p,w,Q.cast_supply,Q.cast_price,div_lt_div_iff_of_pos_right hn]
    exact strict_order _ _ _ t i j e

theorem restricted9 (k n : ℕ)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design k n) .hidden) (write : Compiler (People k) (States n) .hidden) :
    Complete (restricted .hidden (Inverse (H := People k) (S := States n))) :=
  on_subset (locality k n) (faithful k n) _ (inverse k n) satHard lp read build write

end Hidden
end
end Equilibrium.Complexity
