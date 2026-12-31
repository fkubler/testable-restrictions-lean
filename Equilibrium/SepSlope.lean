import Equilibrium.SepEntry

/-!
# Marginal-utility comparisons

For additive utility only comparisons of a good with itself are active.
Two prices in the same column then coincide. For uniform expected utility
the corresponding column needs one scaled rational difference.
-/
namespace Equilibrium.Complexity

/-- Binary arithmetic on two canonical rational fields with a unary scale. -/
def ScaledDifference : Prop :=
  ∃ f, Poly f ∧ ∀ (n : ℕ) (u v : ℚ),
    f (unary n ++ field u ++ field v) = field ((u-v)*(n:ℚ))

namespace MatrixOrder.Sep
open GeneralEntry Certificates

variable {X : Type} {x : X → Word} {h t s : X → ℕ}
    {l : ∀ i, Input (h i) (t i) (s i)} {o : Bool}
    {j : ∀ i, Cols (h i) (t i) (s i)}

local macro "slopeSimp" : tactic => `(tactic|
  simp [entry,Fields.code,Direct.sep,Fields.arms,Fields.diff,
    Fields.Atom.value,Fields.cst,Direct.point,data, *])

section Rank
variable {H T S : ℕ} (L : Input H T S) (a p : Fin H) (u v w : Fin T) (d e : Fin S)
    (obs strict k : Bool)

private theorem add_rank :
    entry obs false strict L (some (.inr (.inr (a,u,d,v,e)),k))
      (some (some (.inr (p,w)))) true =
      if d = e then
        if p = a then
          if w = v then (if w = u then field 0 else field (L.p v e))
          else (if w = u then field (-L.p u d) else field 0)
        else field 0
      else field 0 := by
  by_cases h : d = e
  · subst e
    by_cases hp : p = a
    · subst p
      by_cases hw : w = v
      · subst v
        by_cases hu : w = u
        · subst u; cases strict <;> slopeSimp
        · cases strict <;> slopeSimp
      · by_cases hu : w = u <;> cases strict <;> slopeSimp <;> split_ifs <;> simp_all
    · cases strict <;> slopeSimp
  · slopeSimp

def matchPrice (L : Input H T S) (a p : Fin H) (w v : Fin T) (e : Fin S) :=
  if p = a then (if w = v then L.p v e else 0) else 0

private theorem eu_rank :
    entry obs true strict L (some (.inr (.inr (a,u,d,v,e)),k))
      (some (some (.inr (p,w)))) true =
      field ((matchPrice L a p w v e - matchPrice L a p w u d)*(S:ℚ)) := by
  unfold matchPrice
  rw [sub_mul]
  by_cases hp : p = a
  · subst p
    by_cases hv : w = v <;> by_cases hu : w = u <;> cases strict <;> slopeSimp <;> split_ifs <;> simp
  · cases strict <;> slopeSimp

private theorem slope_rhs (eu : Bool) :
    entry obs eu strict L (some (.inr (.inr (a,u,d,v,e)),k)) none true =
      if eu then field (if strict then 1 else 0)
      else if d = e then field (if strict then 1 else 0) else field 0 := by
  by_cases h : d = e <;> cases eu <;> cases strict <;> slopeSimp

private theorem slope_qty (eu : Bool) (q : Fin S) :
    entry obs eu strict L (some (.inr (.inr (a,u,d,v,e)),k))
      (some (some (.inl (p,w,q)))) true = field 0 := by
  by_cases h : d = e <;> cases eu <;> cases strict <;> slopeSimp

private theorem slope_scale (eu : Bool) :
    entry obs eu strict L (some (.inr (.inr (a,u,d,v,e)),k)) (some none) true = field 0 := by
  by_cases h : d = e <;> cases eu <;> cases strict <;> slopeSimp

end Rank

variable {a p : ∀ i, Fin (h i)} {u v w : ∀ i, Fin (t i)} {d e : ∀ i, Fin (s i)}
    (src : Source x o l) (hj : ColOK x h t s j)

include src in
theorem matchPT (ha : Index x a) (hp : Index x p) (hw : Index x w)
    (hv : Index x v) (he : Index x e) :
    PT x (fun i => field (matchPrice (l i) (a i) (p i) (w i) (v i) (e i))) := by
  simp only [matchPrice,apply_ite field]
  exact eqW hp ha (eqW hw hv (src.price hv he false) (PT.const _ _)) (PT.const _ _)

theorem scalePT {m : X → ℕ} {u v : X → ℚ} (arith : ScaledDifference)
    (hm : PN x m) (hu : PT x (fun i => field (u i))) (hv : PT x (fun i => field (v i))) :
    PT x (fun i => field ((u i-v i)*(m i:ℚ))) := by
  obtain ⟨f,hf,eq⟩ := arith
  exact ((PT.append hm hu).append hv).trans ⟨f,hf,fun _ => eq _ _ _⟩

include src hj in
theorem cmpSlope (ha : Index x a) (hu : Index x u) (hd : Index x d)
    (hv : Index x v) (he : Index x e) (eu strict k : Bool)
    (arith : eu = true → ScaledDifference) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inr (.inr (a i,u i,d i,v i,e i)),k)) (j i) true) := by
  cases hj with
  | rhs =>
    cases eu
    · simp only [slope_rhs,Bool.false_eq_true,if_false]
      exact eqW hd he (PT.const _ _) (PT.const _ _)
    · simp only [slope_rhs,if_true]
      exact PT.const _ _
  | qty => simp only [slope_qty]; exact PT.const _ _
  | scale => simp only [slope_scale]; exact PT.const _ _
  | rank hp hw =>
    cases eu
    · simp only [add_rank]
      exact eqW hd he (eqW hp ha (eqW hw hv
        (eqW hw hu (PT.const _ _) (src.price hv he false))
        (eqW hw hu (src.price hu hd true) (PT.const _ _))) (PT.const _ _)) (PT.const _ _)
    · simp only [eu_rank]
      exact scalePT (arith rfl) src.sizeS (matchPT src ha hp hw hv he) (matchPT src ha hp hw hu hd)


variable {r : ∀ i, Rows (h i) (t i) (s i)}

include src hj in
theorem fixedPT (hr : Good x h t s r) (eu strict b : Bool)
    (arith : eu = true → ScaledDifference) :
    PT x (fun i => entry o eu strict (l i) (r i) (j i) b) := by
  cases hr with
  | start =>
    cases hj <;> simp only [entry,Fields.code,Fields.diff,Fields.Atom.value] <;> apply PT.const
  | qty ha hu hd k => exact quantity hj ha hu hd eu strict b k
  | supply hu hd k => exact supply src hj hu hd eu strict b k
  | money ha hu k => exact money src hj ha hu eu strict b k
  | pos ha hu k => exact pos hj ha hu eu strict b k
  | cmp ha hu hd hv he k =>
    cases b
    · exact cmpQty hj ha hu hd hv he eu strict k
    · exact cmpSlope src hj ha hu hd hv he eu strict k arith

include src hj in
theorem entryPT (hr : Good x h t s r) (eu strict : Bool) (arith : eu = true → ScaledDifference)
    {z : X → Word} (hz : PT x z) (ht : PN x t) :
    PT x (fun i => entry o eu strict (l i) (r i) (j i) (guess (z i) (r i))) := by
  have hb := guessPT hr hz src.sizeH ht src.sizeS
  have y := hb.choose (fixedPT src hj hr eu strict true arith)
    (fixedPT src hj hr eu strict false arith)
  apply y.changeOut
  intro i
  cases guess (z i) (r i) <;> rfl

end MatrixOrder.Sep
end Equilibrium.Complexity
