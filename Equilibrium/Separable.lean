import Equilibrium.Base
import Equilibrium.Supporting

/-!
# Propositions 2 and 3. Separable choice and elimination of hidden shares

The starting point is the finite marginal-utility test (7). The normalized
multipliers in Appendix H have slopes r,1 at the first date and d*s,d at the
second date. Six comparisons are needed for EU and only two for additivity.
We prove the equivalence to (8), the equal-ratio case, and the equivalence
of two-consumer feasibility to the four endpoint tests in Proposition 3.
No assumption orders the actual budget price ratios in Proposition 3.
-/

namespace Equilibrium.Separable
noncomputable section

/-- Purchases are (x,y) and (z,w) at the two dates. -/
def Response (x y z w : ℝ) : Prop := z ≤ x ∨ y ≤ w

def Together (x y z w : ℝ) : Prop :=
  (x ≤ z ∧ y ≤ w) ∨ (z ≤ x ∧ w ≤ y)

/-- Comparison in (7), in both directions. -/
def Down (x y a b : ℝ) : Prop := (x < y → b < a) ∧ (y < x → a < b)

def WeakDown (x y a b : ℝ) : Prop := (x < y → b ≤ a) ∧ (y < x → a ≤ b)

def Within (r x y : ℝ) : Prop := x ≤ y ∧ (r = 1 → x = y)

def Additive (r s x y z w : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Down x z r (d*s) ∧ Down y w 1 d

def WeakAdditive (r s x y z w : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ WeakDown x z r (d*s) ∧ WeakDown y w 1 d

def Expected (r s x y z w : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Down x z r (d*s) ∧ Down y w 1 d ∧
    Down x y r 1 ∧ Down z w (d*s) d ∧ Down x w r d ∧ Down z y (d*s) 1

variable {r s x y z w a b : ℝ}

lemma down (h : x ≤ y) (k : b < a) : Down x y a b :=
  ⟨fun _ => k, fun l => False.elim (not_lt_of_ge h l)⟩

lemma up (h : y ≤ x) (k : a < b) : Down x y a b :=
  ⟨fun l => False.elim (not_lt_of_ge h l), fun _ => k⟩

lemma Down.weak (h : Down x y a b) : WeakDown x y a b :=
  ⟨fun p => (h.1 p).le, fun p => (h.2 p).le⟩

lemma Additive.weak (h : Additive r s x y z w) : WeakAdditive r s x y z w := by
  obtain ⟨d,k,h₁,h₂⟩ := h
  exact ⟨d,k,h₁.weak,h₂.weak⟩

lemma Expected.additive (h : Expected r s x y z w) : Additive r s x y z w := by
  obtain ⟨d,k,h₁,h₂,_⟩ := h
  exact ⟨d,k,h₁,h₂⟩

lemma Within.strict (h : Within r x y) (hr : 1 ≤ r) (k : x < y) : 1 < r := by
  exact lt_of_le_of_ne hr (fun e => k.ne (h.2 e.symm))

lemma within_iff (hr : 1 ≤ r) (ha : 0 < a) : Down x y (a*r) a ↔ Within r x y := by
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun k => ?_), fun e => ?_⟩
    · linarith only [h.2 k, mul_le_mul_of_nonneg_left hr ha.le]
    · subst r
      rcases lt_trichotomy x y with k|k|k
      · exfalso; linarith only [h.1 k]
      · exact k
      · exfalso; linarith only [h.2 k]
  · intro h
    refine ⟨fun k => ?_, fun k => False.elim (not_lt_of_ge h.1 k)⟩
    simpa using mul_lt_mul_of_pos_left (h.strict hr k) ha

lemma expect_make (hr : 1 ≤ r) (hs : 1 ≤ s) (h : Within r x y) (k : Within s z w)
    {d : ℝ} (hd : 0 < d) (xz : Down x z r (d*s)) (yw : Down y w 1 d)
    (xw : Down x w r d) (zy : Down z y (d*s) 1) :
    Expected r s x y z w := by
  have xy : Down x y r 1 := by simpa using (within_iff hr (show (0:ℝ) < 1 by norm_num)).mpr h
  exact ⟨d,hd,xz,yw,xy,(within_iff hs hd).mpr k,xw,zy⟩

lemma expected_within (hr : 1 ≤ r) (hs : 1 ≤ s) (o : Expected r s x y z w) :
    Within r x y ∧ Within s z w := by
  obtain ⟨d,k,_,_,xy,zw,_⟩ := o
  exact ⟨(within_iff hr (show (0:ℝ) < 1 by norm_num)).mp (by simpa using xy),
    (within_iff hs k).mp zw⟩

lemma weak_necessity (hr : 0 < r) (rs : r < s) (h : WeakAdditive r s x y z w) :
    Response x y z w := by
  obtain ⟨d,_,p,q⟩ := h
  by_cases f : z ≤ x
  · exact Or.inl f
  · right
    apply le_of_not_gt
    intro g
    linarith only [rs,p.1 (lt_of_not_ge f),mul_le_mul_of_nonneg_right (q.2 g) (hr.trans rs).le]

lemma strict_equal_necessity (hr : 0 < r) (h : Additive r r x y z w) : Together x y z w := by
  obtain ⟨d,_,p,q⟩ := h
  rcases le_total d 1 with k|k
  · left
    refine ⟨le_of_not_gt (fun u => ?_), le_of_not_gt (fun u => not_lt_of_ge k (q.2 u))⟩
    linarith only [p.2 u,mul_le_mul_of_nonneg_right k hr.le]
  · right
    refine ⟨le_of_not_gt (fun u => ?_), le_of_not_gt (fun u => not_lt_of_ge k (q.1 u))⟩
    linarith only [p.1 u,mul_le_mul_of_nonneg_right k hr.le]

/-- At equal adjusted ratios a linear utility is enough for weak additivity. -/
theorem weak_equal (r x y z w : ℝ) : WeakAdditive r r x y z w := by
  refine ⟨1,one_pos,?_⟩
  simp [WeakDown]

private def Cases (r s x y z w : ℝ) : Prop :=
  Together x y z w ∨ (z ≤ x ∧ y ≤ w ∧ r < s)

private lemma cases_of_response (rs : r < s) (h : Response x y z w) : Cases r s x y z w := by
  rcases h with k|k
  · rcases le_total w y with i|i
    · exact Or.inl (Or.inr ⟨k,i⟩)
    · exact Or.inr ⟨k,i,rs⟩
  · rcases le_total x z with i|i
    · exact Or.inl (Or.inl ⟨i,k⟩)
    · exact Or.inr ⟨i,k,rs⟩

private lemma middle (hr : 0 < r) (rs : r < s) :
    ∃ d : ℝ, 0 < d ∧ r < d*s ∧ d < 1 := by
  have hs := hr.trans rs
  have ratio : r/s < 1 := (div_lt_iff₀ hs).mpr (by simpa using rs)
  obtain ⟨d,h,k⟩ := exists_between ratio
  exact ⟨d,(div_pos hr hs).trans h,(div_lt_iff₀ hs).mp h,k⟩

private lemma additive_suff (hr : 0 < r) (rs : r ≤ s) (h : Cases r s x y z w) :
    Additive r s x y z w := by
  have hs := hr.trans_le rs
  rcases h with (⟨xz,yw⟩|⟨zx,wy⟩)|⟨zx,yw,l⟩
  · obtain ⟨d,hd,k⟩ := exists_between (div_pos hr hs)
    have k' := (lt_div_iff₀ hs).mp k
    have d1 := k.trans_le ((div_le_iff₀ hs).mpr (by simpa using rs) : r/s ≤ 1)
    exact ⟨d,hd,down xz k',down yw d1⟩
  · exact ⟨2,by norm_num,up zx (by linarith only [hr,rs]),up wy (by norm_num)⟩
  · obtain ⟨d,k,i,j⟩ := middle hr l
    exact ⟨d,k,up zx i,down yw j⟩


private lemma expected_suff (hr : 1 ≤ r) (rs : r ≤ s)
    (h : Within r x y) (k : Within s z w) (o : Cases r s x y z w) :
    Expected r s x y z w := by
  have hs := hr.trans rs
  have pr : 0 < r := one_pos.trans_le hr
  have ps : 0 < s := one_pos.trans_le hs
  rcases o with (⟨xz,yw⟩|⟨zx,wy⟩)|⟨zx,yw,l⟩
  · have xw := xz.trans k.1
    rcases lt_or_ge z y with zy|yz
    · have h1 := h.strict hr (xz.trans_lt zy)
      obtain ⟨m,hm,mr⟩ := exists_between h1
      have dm := div_pos (one_pos.trans hm) ps
      have d1 : m/s < 1 := (div_lt_iff₀ ps).mpr (by simpa using mr.trans_le rs)
      have eq := div_mul_cancel₀ m ps.ne'
      exact expect_make hr hs h k dm (down xz (by rw [eq]; exact mr)) (down yw d1)
        (down xw (d1.trans_le hr)) (down zy.le (by rw [eq]; exact hm))
    · obtain ⟨d,hd,ds⟩ := exists_between (div_pos (show (0:ℝ) < 1 by norm_num) ps)
      have d1 := ds.trans_le ((div_le_iff₀ ps).mpr (by simpa using hs) : 1/s ≤ 1)
      have ds1 := (lt_div_iff₀ ps).mp ds
      exact expect_make hr hs h k hd (down xz (ds1.trans_le hr)) (down yw d1)
        (down xw (d1.trans_le hr)) (up yz ds1)
  · have zy := zx.trans h.1
    rcases lt_or_ge x w with xw|wx
    · have h1 := h.strict hr (xw.trans_le wy)
      obtain ⟨d,hd,dr⟩ := exists_between h1
      have rd : r < d*s := by linarith only [rs,mul_lt_mul_of_pos_right hd ps]
      exact expect_make hr hs h k (one_pos.trans hd) (up zx rd) (up wy hd)
        (down xw.le dr) (down zy (hr.trans_lt rd))
    · obtain ⟨d,dr⟩ := exists_gt r
      have hd := hr.trans_lt dr
      have rd : r < d*s := by linarith only [rs,mul_lt_mul_of_pos_right hd ps]
      exact expect_make hr hs h k (one_pos.trans hd) (up zx rd) (up wy hd)
        (up wx dr) (down zy (hr.trans_lt rd))
  · obtain ⟨d,hd,rd,d1⟩ := middle pr l
    exact expect_make hr hs h k hd (up zx rd) (down yw d1)
      (down (h.1.trans yw) (d1.trans_le hr)) (down (zx.trans h.1) (hr.trans_lt rd))

/-- Proposition 2 for strict and weak ordinary additivity at the level of (7). -/
theorem proposition2_additive (hr : 0 < r) (rs : r < s) :
    (Additive r s x y z w ↔ Response x y z w) ∧
    (WeakAdditive r s x y z w ↔ Response x y z w) := by
  have suff : Response x y z w → Additive r s x y z w :=
    fun h => additive_suff hr rs.le (cases_of_response rs h)
  exact ⟨⟨fun h => weak_necessity hr rs h.weak, suff⟩,
    ⟨weak_necessity hr rs, fun h => (suff h).weak⟩⟩

/-- Proposition 2 for strict EU, including the within-date order restrictions. -/
theorem proposition2_eu (hr : 1 ≤ r) (rs : r < s) :
    Expected r s x y z w ↔ Within r x y ∧ Within s z w ∧ Response x y z w := by
  constructor
  · intro o
    obtain ⟨h,k⟩ := expected_within hr (hr.trans rs.le) o
    exact ⟨h,k,weak_necessity (one_pos.trans_le hr) rs o.additive.weak⟩
  · rintro ⟨h,k,g⟩
    exact expected_suff hr rs.le h k (cases_of_response rs g)

/-- Appendix H, the equal-ratio strict cases. -/
theorem additive_equal (hr : 0 < r) :
    Additive r r x y z w ↔ Together x y z w :=
  ⟨strict_equal_necessity hr, fun h => additive_suff hr (le_refl _) (Or.inl h)⟩

theorem eu_equal (hr : 1 ≤ r) :
    Expected r r x y z w ↔ Within r x y ∧ Within r z w ∧ Together x y z w := by
  constructor
  · intro o
    obtain ⟨h,k⟩ := expected_within hr hr o
    exact ⟨h,k,strict_equal_necessity (one_pos.trans_le hr) o.additive⟩
  · rintro ⟨h,k,g⟩
    exact expected_suff hr (le_refl _) h k (Or.inl g)


/-! ## Proposition 3. Endpoint elimination for one of the four cases -/

/-- Any positive-slope affine line. -/
structure Line where
  slope : ℝ
  intercept : ℝ
  pos : 0 < slope

namespace Line

def val (f : Line) (u : ℝ) : ℝ := f.slope * u + f.intercept
def inv (f : Line) (v : ℝ) : ℝ := (v - f.intercept) / f.slope

lemma lower (f : Line) (u v : ℝ) : f.inv v ≤ u ↔ v ≤ f.val u := by
  rw [inv, div_le_iff₀ f.pos, val]
  constructor <;> intro k <;> linarith only [k]

lemma upper (f : Line) (u v : ℝ) : u ≤ f.inv v ↔ f.val u ≤ v := by
  rw [inv, le_div_iff₀ f.pos, val]
  constructor <;> intro k <;> linarith only [k]

/-- At least one endpoint is as good as any point of the interval. -/
lemma extreme (f g : Line) {l u h : ℝ} (p : l ≤ u) (q : u ≤ h) :
    f.val u - g.val u ≤ max (f.val l - g.val l) (f.val h - g.val h) := by
  unfold val
  rcases le_total f.slope g.slope with k|k
  · apply le_trans _ (le_max_left _ _)
    linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr p)]
  · apply le_trans _ (le_max_right _ _)
    linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr q)]

end Line

def Endpoints (a b c d : ℝ) (f g : Line) : Prop :=
  let l := max a (f.inv c)
  let h := min b (g.inv d)
  l ≤ h ∧ 0 ≤ max (f.val l - g.val l) (f.val h - g.val h)

/-- Equation (15) is equivalent to the two comparisons of Proposition 3.
Only the second interval is assumed nonempty. -/
theorem endpoints_iff {a b c d : ℝ} (cd : c ≤ d) (f g : Line) :
    (∃ u v, a ≤ u ∧ u ≤ b ∧ c ≤ v ∧ v ≤ d ∧ g.val u ≤ v ∧ v ≤ f.val u) ↔
    Endpoints a b c d f g := by
  constructor
  · rintro ⟨u,v,au,ub,cv,vd,gv,vf⟩
    have lu := max_le au ((f.lower u c).mpr (cv.trans vf))
    have uh := le_min ub ((g.upper u d).mpr (gv.trans vd))
    exact ⟨lu.trans uh, (sub_nonneg.mpr (gv.trans vf)).trans (f.extreme g lu uh)⟩
  · let l := max a (f.inv c)
    let h := min b (g.inv d)
    rintro ⟨lh,ok⟩
    have witness : ∃ u, l ≤ u ∧ u ≤ h ∧ g.val u ≤ f.val u := by
      rcases le_max_iff.mp ok with p|p
      · exact ⟨l,le_refl _,lh,sub_nonneg.mp p⟩
      · exact ⟨h,lh,le_refl _,sub_nonneg.mp p⟩
    obtain ⟨u,lu,uh,q⟩ := witness
    obtain ⟨au,cf⟩ := max_le_iff.mp lu
    obtain ⟨ub,gd⟩ := le_min_iff.mp uh
    exact ⟨u,max c (g.val u),au,ub,le_max_left _ _,
      max_le cd ((g.upper u d).mp gd),le_max_right _ _,max_le ((f.lower u c).mp cf) q⟩

/-- All four choices of upper and lower bounds. -/
def FourTests (a b c d : ℝ) (f₁ f₂ g₁ g₂ : Line) : Prop :=
  Endpoints a b c d f₁ g₁ ∨ Endpoints a b c d f₁ g₂ ∨
  Endpoints a b c d f₂ g₁ ∨ Endpoints a b c d f₂ g₂

theorem four_iff {a b c d : ℝ} (cd : c ≤ d) (f₁ f₂ g₁ g₂ : Line) :
    (∃ u v, (a ≤ u ∧ u ≤ b) ∧ (c ≤ v ∧ v ≤ d) ∧
      (v ≤ f₁.val u ∨ v ≤ f₂.val u) ∧ (g₁.val u ≤ v ∨ g₂.val u ≤ v)) ↔
    FourTests a b c d f₁ f₂ g₁ g₂ := by
  unfold FourTests
  rw [← endpoints_iff cd, ← endpoints_iff cd, ← endpoints_iff cd, ← endpoints_iff cd]
  constructor
  · rintro ⟨u,v,⟨au,ub⟩,⟨cv,vd⟩,f|f,g|g⟩
    · exact Or.inl ⟨u,v,au,ub,cv,vd,g,f⟩
    · exact Or.inr (Or.inl ⟨u,v,au,ub,cv,vd,g,f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u,v,au,ub,cv,vd,g,f⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u,v,au,ub,cv,vd,g,f⟩))
  · rintro (p|p|p|p) <;> obtain ⟨u,v,au,ub,cv,vd,g,f⟩ := p
    · exact ⟨u,v,⟨au,ub⟩,⟨cv,vd⟩,Or.inl f,Or.inl g⟩
    · exact ⟨u,v,⟨au,ub⟩,⟨cv,vd⟩,Or.inl f,Or.inr g⟩
    · exact ⟨u,v,⟨au,ub⟩,⟨cv,vd⟩,Or.inr f,Or.inl g⟩
    · exact ⟨u,v,⟨au,ub⟩,⟨cv,vd⟩,Or.inr f,Or.inr g⟩


/-! ## From actual budgets and marginal comparisons to the endpoint test -/

inductive Model where
  | additive
  | weakAdditive
  | eu
  deriving DecidableEq

def Supports (m : Model) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
  match m with
  | .additive => Additive
  | .weakAdditive => WeakAdditive
  | .eu => Expected

def OrderAt (m : Model) (r x y : ℝ) : Prop := m = .eu → Within r x y

theorem supports_iff (m : Model) (hr : 0 < r) (rs : r < s) (h : m = .eu → 1 ≤ r) :
    Supports m r s x y z w ↔ OrderAt m r x y ∧ OrderAt m s z w ∧ Response x y z w := by
  cases m with
  | additive => simpa [Supports,OrderAt] using (proposition2_additive (x := x) (y := y)
      (z := z) (w := w) hr rs).1
  | weakAdditive => simpa [Supports,OrderAt] using (proposition2_additive (x := x) (y := y)
      (z := z) (w := w) hr rs).2
  | eu => simpa [Supports,OrderAt] using (proposition2_eu (x := x) (y := y)
      (z := z) (w := w) (h rfl) rs)

/-- One normalized observation. q is the actual price of the first good
in units of the second, and A and B are the two normalized incomes. -/
structure Date where
  q : ℝ
  W : ℝ
  V : ℝ
  A : ℝ
  B : ℝ
  pq : 0 < q
  balance : A + B = q * W + V

namespace Date

variable (t : Date)

/-- Prices are sorted within a date for EU. For ordinary additivity
the adjusted price ratio is just the actual price ratio. -/
def Consistent (m : Model) (r : ℝ) : Prop :=
  (m = .eu → 1 ≤ r ∧ (r = 1 → t.W = t.V)) ∧ (m ≠ .eu → r = t.q)

/-- Original constraints (6). A receives (x,y) and B receives (z,w). -/
def Choices (x y z w : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧
  t.q*x + y = t.A ∧ t.q*z + w = t.B ∧ x+z = t.W ∧ y+w = t.V

def sndA (u : ℝ) := t.A - t.q*u
def sndB (u : ℝ) := t.V - t.sndA u
def fstB (u : ℝ) := t.W - u

lemma choices_unique (h : t.Choices x y z w) :
    y = t.sndA x ∧ z = t.fstB x ∧ w = t.sndB x := by
  obtain ⟨_,_,_,_,h,_,k,l⟩ := h
  unfold sndB sndA fstB
  exact ⟨by linarith only [h],by linarith only [k],by linarith only [l,h]⟩

lemma budgetA (u : ℝ) : t.q*u + t.sndA u = t.A := by simp [sndA]
lemma budgetB (u : ℝ) : t.q*t.fstB u + t.sndB u = t.B := by
  unfold fstB sndB sndA
  linarith only [t.balance]

def cap (m : Model) (income : ℝ) : ℝ :=
  if m = .eu then income / (1 + t.q) else income / t.q

def low (m : Model) := max 0 (t.W - t.cap m t.B)
def high (m : Model) := min t.W (t.cap m t.A)

lemma cap_iff (m : Model) {i : ℝ} (p : 0 ≤ x) (b : t.q*x + y = i) :
    x ≤ t.cap m i ↔ 0 ≤ y ∧ (m = .eu → x ≤ y) := by
  by_cases h : m = .eu
  · have j := add_pos (show (0:ℝ) < 1 by norm_num) t.pq
    rw [cap,if_pos h,le_div_iff₀ j]
    constructor
    · intro k
      have l : x ≤ y := by linarith only [b,k]
      exact ⟨p.trans l,fun _ => l⟩
    · rintro ⟨_,g⟩
      linarith only [b,g h]
  · rw [cap, if_neg h,le_div_iff₀ t.pq]
    constructor
    · intro k
      exact ⟨by linarith only [b,k],fun l => False.elim (h l)⟩
    · rintro ⟨g,_⟩
      linarith only [b,g]

/-- At tied adjusted prices, equality of aggregate quantities forces both
buyers to consume equal amounts of the two goods. -/
theorem interval_iff (m : Model) (cons : t.Consistent m r) (u : ℝ) :
    (t.low m ≤ u ∧ u ≤ t.high m) ↔
      t.Choices u (t.sndA u) (t.fstB u) (t.sndB u) ∧
      OrderAt m r u (t.sndA u) ∧ OrderAt m r (t.fstB u) (t.sndB u) := by
  have clearX : u + t.fstB u = t.W := by simp [fstB]
  have clearY : t.sndA u + t.sndB u = t.V := by simp [sndB]
  rw [low, high, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨p,k⟩,j,i⟩
    have q : 0 ≤ t.fstB u := by linarith only [j,clearX]
    have l : t.fstB u ≤ t.cap m t.B := by linarith only [clearX,k]
    obtain ⟨a,h⟩ := (t.cap_iff m p (t.budgetA u)).mp i
    obtain ⟨b,g⟩ := (t.cap_iff m q (t.budgetB u)).mp l
    refine ⟨⟨p,a,q,b,t.budgetA u,t.budgetB u,clearX,clearY⟩,
      fun e => ⟨h e,fun f => ?_⟩,fun e => ⟨g e,fun f => ?_⟩⟩
    · linarith only [h e,g e,clearX,clearY,(cons.1 e).2 f]
    · linarith only [h e,g e,clearX,clearY,(cons.1 e).2 f]
  · rintro ⟨⟨p,a,q,b,i,j,_,_⟩,h,g⟩
    have l := (t.cap_iff m q j).mpr ⟨b,fun e => (g e).1⟩
    exact ⟨⟨p,by linarith only [l,clearX]⟩,by linarith only [q,clearX],
      (t.cap_iff m p i).mpr ⟨a,fun e => (h e).1⟩⟩

end Date


/-- Simultaneous feasibility of (6) and (7), with the slopes normalized
as in Appendix H and all eight purchases unknown. -/
def Rationalizes (m : Model) (r s : ℝ) (t t' : Date) : Prop :=
  ∃ x y z w x' y' z' w', t.Choices x y z w ∧ t'.Choices x' y' z' w' ∧
    Supports m r s x y x' y' ∧ Supports m r s z w z' w'

def identityLine : Line := ⟨1,0,one_pos⟩
def firstLower (t t' : Date) : Line := ⟨1,t'.W - t.W,one_pos⟩
def secondUpper (t t' : Date) : Line :=
  ⟨t.q / t'.q,(t'.A - t.A)/t'.q,div_pos t.pq t'.pq⟩
def secondLower (t t' : Date) : Line :=
  ⟨t.q / t'.q,(t'.A - t.A + (t.V - t'.V))/t'.q,div_pos t.pq t'.pq⟩

lemma upper_iff (t t' : Date) (u v : ℝ) :
    Response u (t.sndA u) v (t'.sndA v) ↔
      (v ≤ identityLine.val u ∨ v ≤ (secondUpper t t').val u) := by
  have eq : (secondUpper t t').val u = (t'.A - t.A + t.q*u)/t'.q := by
    simp only [secondUpper,Line.val, div_mul_eq_mul_div, ← add_div, add_comm (t.q*u)]
  rw [eq, le_div_iff₀ t'.pq]
  simp only [identityLine, Line.val, one_mul, add_zero, Response,Date.sndA]
  exact or_congr Iff.rfl (by constructor <;> intro k <;> linarith only [k])

lemma lower_iff (t t' : Date) (u v : ℝ) :
    Response (t.fstB u) (t.sndB u) (t'.fstB v) (t'.sndB v) ↔
      ((firstLower t t').val u ≤ v ∨ (secondLower t t').val u ≤ v) := by
  have eq : (secondLower t t').val u = (t'.A - t.A + (t.V - t'.V) + t.q*u)/t'.q := by
    simp only [secondLower,Line.val, div_mul_eq_mul_div, ← add_div, add_comm (t.q*u)]
  rw [eq, div_le_iff₀ t'.pq]
  simp only [firstLower, Line.val, one_mul, Response,Date.fstB,Date.sndB,Date.sndA]
  apply or_congr <;> constructor <;> intro k <;> linarith only [k]

def Tests (m : Model) (t t' : Date) : Prop :=
  FourTests (t.low m) (t.high m) (t'.low m) (t'.high m) identityLine
    (secondUpper t t') (firstLower t t') (secondLower t t')

/-- Proposition 3. The four endpoint tests are necessary and sufficient
under the price and tied-supply conditions. A reversed first interval
forces the endpoint tests to fail, so only the second is assumed nonempty. -/
theorem proposition3 (m : Model) (t t' : Date) (hc : t.Consistent m r)
    (hc' : t'.Consistent m s) (rs : r < s) (nonempty : t'.low m ≤ t'.high m) :
    Rationalizes m r s t t' ↔ Tests m t t' := by
  have hr : 0 < r := by
    by_cases h : m = .eu
    · exact one_pos.trans_le (hc.1 h).1
    · rw [hc.2 h]; exact t.pq
  have hs : m = .eu → 1 ≤ r := fun e => (hc.1 e).1
  unfold Tests
  rw [← four_iff nonempty]
  constructor
  · rintro ⟨x,y,z,w,x',y',z',w',h,k,p,q⟩
    obtain ⟨rfl,rfl,rfl⟩ := t.choices_unique h
    obtain ⟨rfl,rfl,rfl⟩ := t'.choices_unique k
    obtain ⟨i,j,a⟩ := (supports_iff m hr rs hs).mp p
    obtain ⟨i',j',b⟩ := (supports_iff m hr rs hs).mp q
    exact ⟨x,x',(t.interval_iff m hc x).mpr ⟨h,i,i'⟩,
      (t'.interval_iff m hc' x').mpr ⟨k,j,j'⟩,
      (upper_iff t t' x x').mp a,(lower_iff t t' x x').mp b⟩
  · rintro ⟨u,v,lu,lv,g,f⟩
    obtain ⟨h,i,i'⟩ := (t.interval_iff m hc u).mp lu
    obtain ⟨k,j,j'⟩ := (t'.interval_iff m hc' v).mp lv
    exact ⟨_,_,_,_,_,_,_,_,h,k,(supports_iff m hr rs hs).mpr
      ⟨i,j,(upper_iff t t' u v).mpr g⟩,(supports_iff m hr rs hs).mpr
      ⟨i',j',(lower_iff t t' u v).mpr f⟩⟩

end
end Equilibrium.Separable


/-! ## The utility interpretation of the endpoint criterion

Both dates and both goods are indexed by Bool. The false index comes
first in each ordering. Positive weights may vary across dates for EU.
Use weights identically one for ordinary additive preferences.
-/

namespace Equilibrium.Separable
noncomputable section
open Equilibrium.CommonBeliefs

abbrev Table := Bool → Bool → ℝ

def table (x y z w : ℝ) : Table
  | false, false => x
  | false, true => y
  | true, false => z
  | true, true => w

def Utilities (m : Model) (p π X : Table) : Prop :=
  match m with
  | .eu => ∃ u, Bernoulli u ∧ ∀ t, Optimal (p t) (π t) (X t) (fun _ => u)
  | .additive => ∃ u, (∀ i, Bernoulli (u i)) ∧ ∀ t, Optimal (p t) (π t) (X t) u
  | .weakAdditive => ∃ u, (∀ i, IncreasingConcave (u i)) ∧ ∀ t, Optimal (p t) (π t) (X t) u

def Rel (m : Model) (a b : ℝ) : Prop := if m = .weakAdditive then a ≤ b else a < b

def Checks (m : Model) (X P : Table) : Prop :=
  ∀ t i s j, i = j ∨ m = .eu → X s j < X t i → Rel m (P t i) (P s j)

lemma checks_scale (m : Model) (X P : Table) {k : ℝ} (hk : 0 < k) :
    Checks m X (fun t i => k * P t i) ↔ Checks m X P := by
  have cmp (a b : ℝ) : Rel m (k*a) (k*b) ↔ Rel m a b := by
    unfold Rel
    split
    · constructor
      · intro le
        exact le_of_not_gt (fun h => not_lt_of_ge le (mul_lt_mul_of_pos_left h hk))
      · exact fun h => mul_le_mul_of_nonneg_left h hk.le
    · constructor
      · intro lt
        exact lt_of_not_ge (fun h => not_lt_of_ge (mul_le_mul_of_nonneg_left h hk.le) lt)
      · exact fun h => mul_lt_mul_of_pos_left h hk
  unfold Checks
  simp only [cmp]

def Ratios (ρ : Table) (r s : ℝ) : Prop :=
  ρ false false = r * ρ false true ∧ ρ true false = s * ρ true true

variable {m : Model} {p π ρ X : Table} {r s x y z w : ℝ}

lemma scaled_form (h : Ratios ρ r s) (hρ : ∀ t i, 0 < ρ t i)
    (μ : Bool → ℝ) (hm : ∀ t, 0 < μ t) :
    ∃ k d : ℝ, 0 < k ∧ 0 < d ∧
      (fun t i => μ t * ρ t i) = (fun t i => k * table r 1 (d*s) d t i) := by
  let k := μ false * ρ false true
  have pk : 0 < k := mul_pos (hm _) (hρ _ _)
  let d := μ true * ρ true true / k
  have eq : k*d = μ true * ρ true true := mul_div_cancel₀ _ pk.ne'
  refine ⟨k,d,pk,div_pos (mul_pos (hm _) (hρ _ _)) pk,?_⟩
  funext t i
  cases t <;> cases i <;> simp only [table]
  · rw [h.1]; unfold k; ring
  · rw [mul_one]
  · rw [h.2,← mul_assoc k d s,eq]; ring
  · exact eq.symm

lemma checks_iff (h : Ratios ρ r s) (hρ : ∀ t i, 0 < ρ t i) :
    (∃ μ : Bool → ℝ, (∀ t, 0 < μ t) ∧ Checks m X (fun t i => μ t * ρ t i)) ↔
    (∃ d : ℝ, 0 < d ∧ Checks m X (table r 1 (d*s) d)) := by
  constructor
  · rintro ⟨μ,hm,ok⟩
    obtain ⟨k,d,hk,hd,eq⟩ := scaled_form h hρ μ hm
    rw [eq,checks_scale _ _ _ hk] at ok
    exact ⟨d,hd,ok⟩
  · rintro ⟨d,hd,ok⟩
    let μ : Bool → ℝ := fun t => (if t then d else 1) / ρ t true
    have hm (t : Bool) : 0 < μ t :=
      div_pos (by split <;> first | exact hd | exact one_pos) (hρ t true)
    have eq : (fun t i => μ t * ρ t i) = table r 1 (d*s) d := by
      funext t i
      have pf := (hρ false true).ne'
      have pt := (hρ true true).ne'
      cases t <;> cases i <;> simp [μ,table,h.1,h.2,pf,pt]
      all_goals field_simp <;> ring
    exact ⟨μ,hm,by rw [eq]; exact ok⟩

lemma checks_table (m : Model) (r s x y z w : ℝ) :
    (∃ d : ℝ, 0 < d ∧ Checks m (table x y z w) (table r 1 (d*s) d)) ↔
    Supports m r s x y z w := by
  cases m <;> apply exists_congr <;> intro d <;>
    simp [Expected, Additive, WeakAdditive, Down, WeakDown, Checks, Rel, table, Bool.forall_bool] <;> tauto


lemma utility_checks (m : Model) (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i)
    (hx : ∀ t i, 0 ≤ X t i) :
    Utilities m p π X ↔
      ∃ μ : Bool → ℝ, (∀ t, 0 < μ t) ∧ Checks m X (fun t i => μ t * (p t i / π t i)) := by
  cases m with
  | eu =>
    rw [Utilities, ← lemma1_eu hp hπ hx]
    simp [Checks,Rel,Supported]
  | additive =>
    rw [Utilities, ← lemma1_additive hp hπ hx]
    constructor
    · rintro ⟨μ,hm,h⟩
      refine ⟨μ,hm,?_⟩
      rintro t i v j (rfl|e)
      · exact h t i v
      · cases e
    · rintro ⟨μ,hm,h⟩
      exact ⟨μ,hm, fun t i v => h t i v i (Or.inl rfl)⟩
  | weakAdditive =>
    rw [Utilities, ← lemma1_additive_weak hp hπ hx]
    constructor
    · rintro ⟨μ,hm,h⟩
      refine ⟨μ,hm,?_⟩
      rintro t i v j (rfl|e)
      · exact h t i v
      · cases e
    · rintro ⟨μ,hm,h⟩
      exact ⟨μ,hm, fun t i v => h t i v i (Or.inl rfl)⟩

/-- Utility maximization and the normalized slope comparisons are equivalent. -/
theorem utility_iff (m : Model) (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i)
    (h : Ratios (fun t i => p t i / π t i) r s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    Utilities m p π (table x y z w) ↔ Supports m r s x y z w := by
  have hn : ∀ t i, 0 ≤ table x y z w t i := by
    intro t i
    cases t <;> cases i <;> first | exact hx | exact hy | exact hz | exact hw
  rw [utility_checks m hp hπ hn,checks_iff h (fun t i => div_pos (hp t i) (hπ t i)),checks_table]

/-- Proposition 2, starting from utility maximization at the two observed
budget lines. -/
theorem proposition2 (m : Model) (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i)
    (h : Ratios (fun t i => p t i / π t i) r s)
    (hr : 0 < r) (rs : r < s) (h1 : m = .eu → 1 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    Utilities m p π (table x y z w) ↔
      OrderAt m r x y ∧ OrderAt m s z w ∧ Response x y z w :=
  (utility_iff m hp hπ h hx hy hz hw).trans (supports_iff m hr rs h1)


/-- Two agents both maximize their own fixed utility and clear all markets.
Here π is known. In the additive case use π(t,i) = 1 for both goods. -/
def Market (m : Model) (π : Table) (t t' : Date) : Prop :=
  ∃ x y z w x' y' z' w', t.Choices x y z w ∧ t'.Choices x' y' z' w' ∧
    Utilities m (table t.q 1 t'.q 1) π (table x y x' y') ∧
    Utilities m (table t.q 1 t'.q 1) π (table z w z' w')

/-- Proposition 3 at the level of the actual maximization problem. The
first and second coordinates can already have been relabeled for EU. -/
theorem proposition3_utility (m : Model) (t t' : Date) (hc : t.Consistent m r)
    (hc' : t'.Consistent m s) (rs : r < s) (nonempty : t'.low m ≤ t'.high m)
    (hπ : ∀ t i, 0 < π t i)
    (h : Ratios (fun d i => table t.q 1 t'.q 1 d i / π d i) r s) :
    Market m π t t' ↔ Tests m t t' := by
  have hp : ∀ d i, 0 < table t.q 1 t'.q 1 d i := by
    intro d i
    cases d <;> cases i <;> first | exact t.pq | exact t'.pq | exact one_pos
  rw [← proposition3 m t t' hc hc' rs nonempty]
  constructor
  · rintro ⟨x,y,z,w,x',y',z',w',a,b,j,k⟩
    exact ⟨x,y,z,w,x',y',z',w',a,b,(utility_iff m hp hπ h a.1 a.2.1 b.1 b.2.1).mp j,
      (utility_iff m hp hπ h a.2.2.1 a.2.2.2.1 b.2.2.1 b.2.2.2.1).mp k⟩
  · rintro ⟨x,y,z,w,x',y',z',w',a,b,j,k⟩
    exact ⟨x,y,z,w,x',y',z',w',a,b,(utility_iff m hp hπ h a.1 a.2.1 b.1 b.2.1).mpr j,
      (utility_iff m hp hπ h a.2.2.1 a.2.2.2.1 b.2.2.1 b.2.2.2.1).mpr k⟩

end
end Equilibrium.Separable

