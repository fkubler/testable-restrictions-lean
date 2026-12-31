import Equilibrium.RankSize
import Equilibrium.Certificates
import Equilibrium.CertificateSize

/-!
# Appendix D, rational input to the verifier

Synthesize the prices, supplies and incomes directly over ℚ from the
bounded rankings. The real interpretation is exactly the economic instance,
so the same formula also decides whether the LP checker has a valid guess.
-/

namespace Equilibrium.Reductions.D.RankVerifier

open RankSize Replication
variable {V X C : Type}

section Arithmetic
variable (A : Rankings V)

def smallQ (t : V) : ℚ := (1 + 1 / ((A.rank t 0 : ℚ) + 1)) / 100

def partQ (t : V) (i : Fin 3) : ℚ :=
  smallQ A t * 1000 ^ A.rank t i / 1000 ^ A.cap t i

def leftoverQ (t : V) : ℚ :=
  if A.top t = 0 then 1 - partQ A t 1 - partQ A t 2
  else if A.top t = 1 then 1 - partQ A t 0 - partQ A t 2
  else 1 - partQ A t 0 - partQ A t 1

def unitQ (t : V) (i : Fin 3) : ℚ :=
  (if i = A.top t then leftoverQ A t else smallQ A t) / 1000 ^ A.cap t i

/-- Rational arithmetic for the 4+n prices. -/
def priceQ (n : ℕ) (t : V) : Goods n → ℚ
  | .inl i => unitQ A t i
  | .inr _ => 1 - unitQ A t 0 + (unitQ A t 0)^2

/-- Rational arithmetic for the 4+n aggregate quantities. -/
def stockQ (n : ℕ) (t : V) : Goods n → ℚ
  | .inl i => 1000 ^ A.rank t i +
    if i = 0 then (1 - 2*unitQ A t 0) / (1 - (unitQ A t 0)^2) else 0
  | .inr _ => (1 / (1 - (unitQ A t 0)^2)) / ((n:ℚ)+1)

theorem cast_unit (t : V) (i : Fin 3) : (unitQ A t i : ℝ) = A.unit t i := by
  unfold unitQ Rankings.unit Rankings.coeff leftoverQ Rankings.residual
  split_ifs <;> simp only [partQ,smallQ,Rankings.part,Rankings.small,contribution] <;>
    push_cast <;> rfl

theorem cast_price (n : ℕ) :
    Certificates.reals (priceQ A n) = fun t => prices n (A.economy.p t) := by
  funext t i
  cases i with
  | inl i =>
    change (unitQ A t i : ℝ) = A.prices t i.castSucc
    rw [cast_unit]
    fin_cases i <;> rfl
  | inr j =>
    change ((1 - unitQ A t 0 + (unitQ A t 0)^2 : ℚ) : ℝ) = 1 - A.z t + A.z t^2
    push_cast
    rw [cast_unit]
    rfl

theorem cast_stock (n : ℕ) :
    Certificates.reals (stockQ A n) = supply A.economy n := by
  funext t i
  cases i with
  | inl i =>
    change (stockQ A n t (.inl i) : ℝ) = A.first t i.castSucc + A.second t i.castSucc
    fin_cases i <;> simp [stockQ,cast_unit,Rankings.first,Rankings.second,Rankings.vec,Rankings.z]
  | inr j =>
    change ((1 / (1 - (unitQ A t 0)^2) / ((n:ℚ)+1) : ℚ) : ℝ) =
      (0 + 1 / (1 - A.z t^2))/((n:ℝ)+1)
    push_cast
    rw [cast_unit,zero_add]
    rfl

theorem price_pos (n : ℕ) (t i) : 0 < priceQ A n t i := by
  have hp := prices_positive A n t i
  rw [← show Certificates.reals (priceQ A n) t i = _ from
    congrFun (congrFun (cast_price A n) t) i] at hp
  unfold Certificates.reals at hp
  exact_mod_cast hp

theorem stock_pos (n : ℕ) (t i) : 0 < stockQ A n t i := by
  have hw := supply_positive A n t i
  rw [← cast_stock A n] at hw
  unfold Certificates.reals at hw
  exact_mod_cast hw

end Arithmetic


noncomputable section

/-- This table is indexed by the exact type of active observations. -/
structure Input (T S : Type) where
  p : T → S → ℚ
  w : T → S → ℚ
  m : Bool → T → ℚ
  hp : ∀ t i, 0 < p t i
  hw : ∀ t i, 0 < w t i
  unit : ∀ h t, m h t = 1

def fromRankings (A : Rankings V) (n : ℕ) : Input V (Goods n) :=
  ⟨priceQ A n, stockQ A n, fun _ _ => 1, price_pos A n, stock_pos A n, fun _ _ => rfl⟩

private theorem twoPeople (x : Bool → ℝ) : ∑ h, x h = x false + x true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp

/-- Price interpretation also transports the entire utility maximization
predicate. No extra assumption about the choices is used. -/
theorem economic_iff (A : Rankings V) (n : ℕ) :
    let E := fromRankings A n
    Economic A n ↔ Certificates.General E.p E.w E.m E.hp := by
  intro E
  have P : Certificates.reals E.p = fun t => prices n (A.economy.p t) := cast_price A n
  have W : Certificates.reals E.w = supply A.economy n := cast_stock A n
  have B : vectorBudgets (Certificates.reals E.p) (Certificates.positive E.hp) =
      vectorBudgets (fun t => prices n (A.economy.p t)) (prices_positive A n) := by
    congr 1
  unfold Economic Certificates.General
  apply exists_congr
  intro z
  simp only [Certificates.Clears,Certificates.Budget,BudgetClear,bill,P,W,E.unit,
    Rat.cast_one,twoPeople,B,and_assoc]

variable [Fintype X] [Fintype C] (G : C → Pos → X × Bool)

abbrev Date := Subtype (Active (graphLayout G))

instance dateFintype : Fintype (Date G) := by
  letI : Finite (Date G) := (graphLists G).finite_dates
  exact Fintype.ofFinite _

instance dateNonempty : Nonempty (Date G) := ⟨⟨Node.occ (.inr none) .a,trivial⟩⟩

/-- Standalone mapping from an arbitrary signed instance and n extra goods.
Exactly two consumers, unit incomes and strictly positive rational inputs. -/
def synthesize (n : ℕ) : Input (Date G) (Goods n) := fromRankings (signedRankings G) n

theorem signed_to_general (n : ℕ) :
    let E := synthesize G n
    Selection.ThreeSAT G ↔ Certificates.General E.p E.w E.m E.hp := by
  exact (signed_size G n).2.2.2.2.2.symm.trans (economic_iff (signedRankings G) n)

theorem signed_to_verifier (n : ℕ) :
    let E := synthesize G n
    Selection.ThreeSAT G ↔ ∃ b,
      Certificates.verifies (Certificates.generalTable E.p E.w E.m) b :=
  (signed_to_general G n).trans
    (Certificates.general_iff _ _ _ (synthesize G n).hp)

theorem date_count :
    Fintype.card (Date G) ≤ 4*signedLimit (Fintype.card X) (Fintype.card C)+3 := by
  rw [← Nat.card_eq_fintype_card]
  exact (signed_size G 0).2.1


open Certificates

/-- The non-strict bound from the ranking construction becomes a strict
binary width after adding one bit. -/
theorem binary_width {k : ℕ} {q : ℚ} (h : Binary k (q : ℝ)) : Width (k+1) q := by
  obtain ⟨p,r,lp,lr,hr,eq⟩ := h
  have pos : 0 < (2:ℕ)^k := by positivity
  refine ⟨p,r,by positivity,?_,?_,?_⟩
  · rw [Int.natAbs_natCast,pow_succ]; omega
  · rw [Int.natAbs_natCast,pow_succ]; omega
  · apply Rat.cast_injective (α := ℝ)
    push_cast
    exact eq

def magnitude (v c n : ℕ) := bitLimit (4*signedLimit v c + 2) n + 1

/-- Bit widths of the actual rational input sent to the verifier. -/
theorem input_width (n : ℕ) :
    let E := synthesize G n
    let d := magnitude (Fintype.card X) (Fintype.card C) n
    InputWidth d E.p ∧ InputWidth d E.w ∧ InputWidth d E.m := by
  intro E d
  have both := (signed_size G n).2.2.2.2.1
  refine ⟨fun t i => ?_,fun t i => ?_,fun h t => ?_⟩
  · apply binary_width
    change Binary _ (reals (priceQ (signedRankings G) n) t i)
    rw [cast_price]
    exact (both t i).2.2.1
  · apply binary_width
    change Binary _ (reals (stockQ (signedRankings G) n) t i)
    rw [cast_stock]
    exact (both t i).2.2.2
  · rw [E.unit]
    exact Width.one (by unfold d magnitude; omega)

/-- The bound applies to each LP generated by any Boolean guess. -/
theorem lp_width (n : ℕ) (g : GeneralRows Bool (Date G) (Goods n) → Bool) :
    let E := synthesize G n
    let d := magnitude (Fintype.card X) (Fintype.card C) n
    (compile (generalTable E.p E.w E.m) g).Fits (d+d+1) := by
  intro E d
  obtain ⟨u,v,w⟩ := input_width G n
  exact general_width (by unfold magnitude; omega) u v w g


/-- One polynomial dominating the input dimensions and magnitude. -/
def bound (v c n : ℕ) := 4*signedLimit v c + 3 + (4+n) + magnitude v c n

theorem packet_bound (n : ℕ) :
    let s := bound (Fintype.card X) (Fintype.card C) n
    let d := magnitude (Fintype.card X) (Fintype.card C) n
    let r := Fintype.card (GeneralRows Bool (Date G) (Goods n))
    let l := Fintype.card (Var Bool (Date G) (Goods n))
    r ≤ 5*s^5 ∧ packetBits r l (d+d+1) ≤ 533*s^9 := by
  intro s d r l
  obtain ⟨eqr,eql⟩ := general_size Bool (Date G) (Goods n)
  unfold r l
  rw [eqr,eql,Fintype.card_bool,dimension]
  have td := date_count G
  have ht : Fintype.card (Date G) ≤ s := td.trans (by unfold s bound; omega)
  have hn : 2 ≤ s := by unfold s bound; omega
  have hg : 4+n ≤ s := by unfold s bound; omega
  have hd : d ≤ s := by unfold s bound d; omega
  exact polynomial_packet (by omega) hn ht hg hd (by omega) (.inl rfl)

end
end Equilibrium.Reductions.D.RankVerifier
