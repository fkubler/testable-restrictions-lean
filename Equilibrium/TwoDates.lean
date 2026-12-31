import Equilibrium.Base
import Equilibrium.Market

/-!
# Two consumers and two dates (Theorem 1, Corollary 1, Section 3.2)

All quantities and prices are real.  The proof works in the two coordinates
that are relatively cheap, namely the first good at date one and the second
good at date two.  An allocation is represented by the amounts purchased of
these goods.  The remaining amounts are fixed by the two budget equations.
The test for zero incomes and supplies is proved first.  Its specialization
to positive data gives the four tests and the extra equality case.

Here "strict" means strict WARE and "weak" means the two-observation GARP
condition, both phrased in terms of actual cross-expenditures.
-/

namespace Equilibrium.TwoDates
noncomputable section

/-- A single clearing equation and the two budget caps in one coordinate. -/
structure Row where
  total : ℝ
  u : ℝ
  v : ℝ
  nonneg : 0 ≤ total
  hu : 0 ≤ u
  hv : 0 ≤ v
  cover : total ≤ u + v

namespace Row

def Split (r : Row) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ r.u ∧ 0 ≤ y ∧ y ≤ r.v ∧ x + y = r.total

def swap (r : Row) : Row :=
  ⟨r.total, r.v, r.u, r.nonneg, r.hv, r.hu, by rw [add_comm]; exact r.cover⟩

lemma swap_split {r : Row} {x y : ℝ} (h : r.Split x y) : r.swap.Split y x :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, (add_comm _ _).trans h.2.2.2.2⟩

def lo (r : Row) := max 0 (r.total - r.v)
def hi (r : Row) := min r.total r.u

lemma bounds (r : Row) : r.lo ≤ r.hi := by
  exact max_le (le_min r.nonneg r.hu)
    (le_min (sub_le_self _ r.hv) (by linarith only [r.cover]))

lemma choose {r : Row} {x : ℝ} (h : r.lo ≤ x) (k : x ≤ r.hi) :
    r.Split x (r.total - x) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨k₁,k₂⟩ := le_min_iff.mp k
  exact ⟨h₁, k₂, sub_nonneg.mpr k₁, by linarith only [h₂], by ring⟩

lemma some_split (r : Row) : ∃ x y, r.Split x y :=
  ⟨_, _, choose (le_refl _) r.bounds⟩

lemma left {r : Row} {x y a : ℝ} (h : r.Split x y) (ha : a < x) :
    a < r.total ∧ a < r.u := by
  exact ⟨by linarith only [ha, h.2.2.1, h.2.2.2.2], ha.trans_le h.2.1⟩

lemma right {r : Row} {x y c : ℝ} (h : r.Split x y) (hc : c < y) :
    c < r.total ∧ c < r.v :=
  left (swap_split h) hc

lemma buyLeft {r : Row} {a : ℝ} (h : a < r.total ∧ a < r.u) :
    ∃ x y, r.Split x y ∧ a < x :=
  ⟨_, _, choose r.bounds (le_refl _), lt_min h.1 h.2⟩

lemma buyRight {r : Row} {c : ℝ} (h : c < r.total ∧ c < r.v) :
    ∃ x y, r.Split x y ∧ c < y := by
  obtain ⟨y,x,s,k⟩ := buyLeft (r := r.swap) h
  exact ⟨x, y, swap_split s, k⟩

/-- Clamping the midpoint of the open interval to the closed feasible
interval preserves strict inequalities. This also handles a singleton. -/
theorem buyBoth {r : Row} {a c : ℝ} (h : a < r.total ∧ a < r.u)
    (k : c < r.total ∧ c < r.v) (sum : a + c < r.total) :
    ∃ x y, r.Split x y ∧ a < x ∧ c < y := by
  let m := (a + (r.total - c)) / 2
  let x := max r.lo (min r.hi m)
  have lower : r.lo ≤ x := le_max_left _ _
  have upper : x ≤ r.hi := max_le r.bounds (min_le_left _ _)
  have large : a < x := lt_of_lt_of_le
    (lt_min (lt_min h.1 h.2) (show a < m by unfold m; linarith only [sum]))
    (le_max_right _ _)
  have small : x < r.total - c := by
    refine max_lt (max_lt (sub_pos.mpr k.1) ?_) ?_
    · linarith only [k.2]
    · exact lt_of_le_of_lt (min_le_right _ _) (by unfold m; linarith only [sum])
  exact ⟨x, _, choose lower upper, large, by linarith only [small]⟩

end Row

/-- The two inequalities in (11). -/
def Pass (a b x y : ℝ) : Prop := a < x ∨ b < y

/-- GARP also allows both cross-expenditures to be exactly zero net of income. -/
def PassOrTie (a b x y : ℝ) : Prop := Pass a b x y ∨ (x = a ∧ y = b)

/-- A split at each date, together with the two individual tests. -/
def CanSplit (R : ℝ → ℝ → ℝ → ℝ → Prop) (s t : Row) (a b c d : ℝ) : Prop :=
  ∃ x z y w, s.Split x z ∧ t.Split y w ∧ R a b x y ∧ R c d z w

/-- P and Q from Section 3.2 are the same predicate after exchanging goods. -/
def Can (X a b : ℝ) : Prop := a < X ∧ 0 < b

def Boundary (X Y a b c d : ℝ) : Prop :=
  (Can X a b ∧ Can Y d c) ∨ (Can X c d ∧ Can Y b a) ∨
  (Can X a b ∧ Can X c d ∧ a + c < X) ∨
  (Can Y b a ∧ Can Y d c ∧ b + d < Y)

/-- Four rows of the strict test with nonnegative data. The four hypotheses
are the budget identities that determine whether each threshold is affordable. -/
theorem strict_boundary {s t : Row} {a b c d : ℝ}
    (sa : a < s.u ↔ 0 < b) (sc : c < s.v ↔ 0 < d)
    (tb : b < t.u ↔ 0 < a) (td : d < t.v ↔ 0 < c) :
    CanSplit Pass s t a b c d ↔ Boundary s.total t.total a b c d := by
  unfold Boundary Can
  rw [← sa, ← sc, ← tb, ← td]
  constructor
  · rintro ⟨x,z,y,w,h,k,p,q⟩
    rcases p with p|p <;> rcases q with q|q
    · exact Or.inr (Or.inr (Or.inl ⟨Row.left h p, Row.right h q,
        by linarith only [p, q, h.2.2.2.2]⟩))
    · exact Or.inl ⟨Row.left h p, Row.right k q⟩
    · exact Or.inr (Or.inl ⟨Row.right h q, Row.left k p⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨Row.left k p, Row.right k q,
        by linarith only [p, q, k.2.2.2.2]⟩))
  · rintro (⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩)
    · obtain ⟨x,z,h,hx⟩ := Row.buyLeft (r := s) p
      obtain ⟨y,w,k,hw⟩ := Row.buyRight (r := t) q
      exact ⟨x,z,y,w,h,k,Or.inl hx,Or.inr hw⟩
    · obtain ⟨x,z,h,hz⟩ := Row.buyRight (r := s) p
      obtain ⟨y,w,k,hy⟩ := Row.buyLeft (r := t) q
      exact ⟨x,z,y,w,h,k,Or.inr hy,Or.inl hz⟩
    · obtain ⟨x,z,h,hx,hz⟩ := Row.buyBoth (r := s) p q r
      obtain ⟨y,w,k⟩ := t.some_split
      exact ⟨x,z,y,w,h,k,Or.inl hx,Or.inl hz⟩
    · obtain ⟨y,w,k,hy,hw⟩ := Row.buyBoth (r := t) p q r
      obtain ⟨x,z,h⟩ := s.some_split
      exact ⟨x,z,y,w,h,k,Or.inr hy,Or.inr hw⟩

/-- If one person ties, the other buyer's net quantities are fixed. -/
def Remainder (X Y a b c d : ℝ) : Prop :=
  a + c < X ∨ b + d < Y ∨ (a + c = X ∧ b + d = Y)

lemma remainder_iff {X Y a b c d z w : ℝ} (h : a + z = X) (k : b + w = Y) :
    PassOrTie c d z w ↔ Remainder X Y a b c d := by
  constructor
  · rintro ((p|q)|⟨p,q⟩)
    · exact Or.inl (by linarith only [h,p])
    · exact Or.inr (Or.inl (by linarith only [k,q]))
    · exact Or.inr (Or.inr ⟨by linarith only [h,p], by linarith only [k,q]⟩)
  · rintro (p|q|⟨p,q⟩)
    · exact Or.inl (Or.inl (by linarith only [h,p]))
    · exact Or.inl (Or.inr (by linarith only [k,q]))
    · exact Or.inr ⟨by linarith only [h,p], by linarith only [k,q]⟩

def TieRoom (s t : Row) (a b : ℝ) : Prop :=
  s.Split a (s.total - a) ∧ t.Split b (t.total - b)

lemma tie_room {s t : Row} {a b z w : ℝ} (h : s.Split a z) (k : t.Split b w) :
    TieRoom s t a b := by
  have hz : s.total - a = z := by linarith only [h.2.2.2.2]
  have hw : t.total - b = w := by linarith only [k.2.2.2.2]
  unfold TieRoom
  rw [hz,hw]
  exact ⟨h,k⟩

theorem weak_boundary (s t : Row) (a b c d : ℝ) :
    CanSplit PassOrTie s t a b c d ↔
    CanSplit Pass s t a b c d ∨
    ((TieRoom s t a b ∨ TieRoom s.swap t.swap c d) ∧ Remainder s.total t.total a b c d) := by
  constructor
  · rintro ⟨x,z,y,w,h,k,p,q⟩
    rcases p with p|⟨rfl,rfl⟩
    · rcases q with q|⟨rfl,rfl⟩
      · exact Or.inl ⟨x,z,y,w,h,k,p,q⟩
      · right
        refine ⟨Or.inr (tie_room (Row.swap_split h) (Row.swap_split k)), ?_⟩
        rw [Remainder, add_comm a, add_comm b]
        exact (remainder_iff (Row.swap_split h).2.2.2.2 (Row.swap_split k).2.2.2.2).mp (Or.inl p)
    · exact Or.inr ⟨Or.inl (tie_room h k), (remainder_iff h.2.2.2.2 k.2.2.2.2).mp q⟩
  · rintro (⟨x,z,y,w,h,k,p,q⟩ | ⟨h|h,k⟩)
    · exact ⟨x,z,y,w,h,k,Or.inl p,Or.inl q⟩
    · exact ⟨a,_,b,_,h.1,h.2,Or.inr ⟨rfl,rfl⟩,
        (remainder_iff h.1.2.2.2.2 h.2.2.2.2.2).mpr k⟩
    · rw [Remainder, add_comm a, add_comm b] at k
      exact ⟨_,c,_,d,Row.swap_split h.1,Row.swap_split h.2,
        (remainder_iff h.1.2.2.2.2 h.2.2.2.2.2).mpr k, Or.inr ⟨rfl,rfl⟩⟩


/-! ## The simplification when data are positive -/

/-- The four alternatives (i)–(iv) of Theorem 1.
The coordinates of zₐ are a,b and the coordinates of z_b are c,d. -/
def Four (X Y a b c d : ℝ) : Prop :=
  max 0 a + max 0 c < X ∨ max 0 b + max 0 d < Y ∨
  (max 0 a < X ∧ max 0 d < Y) ∨ (max 0 c < X ∧ max 0 b < Y)

/-- Equation (12) in either ordering of consumers. -/
def Extra (X Y a b c d : ℝ) : Prop :=
  (a = X ∧ b = Y ∧ min c d < 0) ∨ (c = X ∧ d = Y ∧ min a b < 0)

lemma boundary_flip {X Y a b c d : ℝ} (h : Boundary Y X b a d c) :
    Boundary X Y a b c d := by
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

lemma clipped_sum {X a c : ℝ} (p : 0 < X) (h : a < X) (k : c < X) (s : a + c < X) :
    max 0 a + max 0 c < X := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 c with hc|hc
  · simpa only [max_eq_right ha, max_eq_right hc] using s
  · simpa only [max_eq_right ha, max_eq_left hc, add_zero] using h
  · simpa only [max_eq_left ha, max_eq_right hc, zero_add] using k
  · simpa only [max_eq_left ha, max_eq_left hc, zero_add] using p

lemma on_same {X Y a b c d : ℝ} (hy : 0 < Y) (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d)
    (h : max 0 a + max 0 c < X) : Boundary X Y a b c d := by
  have a0 := le_max_left (0:ℝ) a
  have c0 := le_max_left (0:ℝ) c
  have aa := le_max_right (0:ℝ) a
  have cc := le_max_right (0:ℝ) c
  have ax : a < X := by linarith only [h, aa, c0]
  have cx : c < X := by linarith only [h, cc, a0]
  by_cases b0 : 0 < b
  · by_cases d0 : 0 < d
    · exact Or.inr (Or.inr (Or.inl ⟨⟨ax,b0⟩, ⟨cx,d0⟩, by linarith only [h, aa, cc]⟩))
    · exact Or.inl ⟨⟨ax,b0⟩, (le_of_not_gt d0).trans_lt hy, hc.resolve_right d0⟩
  · have by' : Can Y b a := ⟨(le_of_not_gt b0).trans_lt hy, ha.resolve_right b0⟩
    by_cases d0 : 0 < d
    · exact Or.inr (Or.inl ⟨⟨cx,d0⟩, by'⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by', ⟨(le_of_not_gt d0).trans_lt hy,
        hc.resolve_right d0⟩, by linarith only [hy, le_of_not_gt d0, le_of_not_gt b0]⟩))

lemma on_different {X Y a b c d : ℝ} (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d)
    (h : max 0 a < X ∧ max 0 d < Y) : Boundary X Y a b c d := by
  obtain ⟨hx,ax⟩ := max_lt_iff.mp h.1
  obtain ⟨hy,dy⟩ := max_lt_iff.mp h.2
  by_cases b0 : 0 < b
  · by_cases c0 : 0 < c
    · exact Or.inl ⟨⟨ax,b0⟩,dy,c0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨⟨ax,b0⟩, ⟨(le_of_not_gt c0).trans_lt hx,
        hc.resolve_left c0⟩, by linarith only [ax,le_of_not_gt c0]⟩))
  · have by' : Can Y b a := ⟨(le_of_not_gt b0).trans_lt hy, ha.resolve_right b0⟩
    by_cases c0 : 0 < c
    · exact Or.inr (Or.inr (Or.inr ⟨by',⟨dy,c0⟩,by linarith only [dy,le_of_not_gt b0]⟩))
    · exact Or.inr (Or.inl ⟨⟨(le_of_not_gt c0).trans_lt hx, hc.resolve_left c0⟩,by'⟩)

theorem boundary_iff_four {X Y a b c d : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d) :
    Boundary X Y a b c d ↔ Four X Y a b c d := by
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩|⟨h,k,s⟩|⟨h,k,s⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨max_lt hx h.1, max_lt hy k.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨max_lt hx h.1, max_lt hy k.1⟩))
    · exact Or.inl (clipped_sum hx h.1 k.1 s)
    · exact Or.inr (Or.inl (clipped_sum hy h.1 k.1 s))
  · rintro (h|h|h|h)
    · exact on_same hy ha hc h
    · exact boundary_flip (on_same hx ha.symm hc.symm h)
    · exact on_different ha hc h
    · exact boundary_flip (on_different ha.symm hc.symm h.symm)


lemma four_flip {X Y a b c d : ℝ} (h : Four Y X b a d c) :
    Four X Y a b c d := by
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

lemma one_tie {X Y a b c d : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ a) (ax : a ≤ X) (by' : b ≤ Y) (h : a + c < X) :
    Four X Y a b c d ∨ (a = X ∧ b = Y ∧ min c d < 0) := by
  have cx : c < X := by linarith only [ha,h]
  rcases ax.eq_or_lt with ax|ax
  · rcases by'.eq_or_lt with by'|by'
    · exact Or.inr ⟨ax, by', lt_of_le_of_lt (min_le_left _ _) (by linarith only [h,ax])⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨max_lt hx cx, max_lt hy by'⟩)))
  · exact Or.inl (Or.inl (clipped_sum hx ax cx h))

lemma two_ties {X Y a b c d : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d) (sumX : a + c = X) (sumY : b + d = Y) :
    Four X Y a b c d := by
  have pos : (0 < c ∧ 0 < b) ∨ (0 < a ∧ 0 < d) := by
    by_cases a0 : 0 < a
    · by_cases d0 : 0 < d
      · exact Or.inr ⟨a0,d0⟩
      · exact Or.inl ⟨hc.resolve_right d0, by linarith only [hy,sumY,le_of_not_gt d0]⟩
    · exact Or.inl ⟨by linarith only [hx,sumX,le_of_not_gt a0], ha.resolve_left a0⟩
  right; right
  rcases pos with ⟨c0,b0⟩|⟨a0,d0⟩
  · exact Or.inl ⟨max_lt hx (by linarith only [c0,sumX]), max_lt hy (by linarith only [b0,sumY])⟩
  · exact Or.inr ⟨max_lt hx (by linarith only [a0,sumX]), max_lt hy (by linarith only [d0,sumY])⟩

lemma tie_test {s t : Row} {a b c d : ℝ} (hx : 0 < s.total) (hy : 0 < t.total)
    (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d)
    (room : TieRoom s t a b) (rem : Remainder s.total t.total a b c d) :
    Four s.total t.total a b c d ∨ (a = s.total ∧ b = t.total ∧ min c d < 0) := by
  have ax := sub_nonneg.mp room.1.2.2.1
  have by' := sub_nonneg.mp room.2.2.2.1
  rcases rem with h|h|⟨h,k⟩
  · exact one_tie hx hy room.1.1 ax by' h
  · rcases one_tie (d := c) hy hx room.2.1 by' ax h with f|⟨e,g,i⟩
    · exact Or.inl (four_flip f)
    · exact Or.inr ⟨g,e,by rw [min_comm]; exact i⟩
  · exact Or.inl (two_ties hx hy ha hc h k)

lemma whole_tie {s t : Row} {a b c d : ℝ} (hx : 0 < s.total) (hy : 0 < t.total)
    (sa : a < s.u ↔ 0 < b) (tb : b < t.u ↔ 0 < a)
    (h : a = s.total ∧ b = t.total ∧ min c d < 0) :
    TieRoom s t a b ∧ Remainder s.total t.total a b c d := by
  rcases h with ⟨rfl,rfl,h⟩
  constructor
  · unfold TieRoom
    rw [sub_self, sub_self]
    exact ⟨⟨hx.le,(sa.mpr hy).le,le_refl _,s.hv,add_zero _⟩,
      ⟨hy.le,(tb.mpr hx).le,le_refl _,t.hv,add_zero _⟩⟩
  · rcases min_lt_iff.mp h with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (Or.inl (by linarith only [h]))

theorem weak_four {s t : Row} {a b c d : ℝ} (hx : 0 < s.total) (hy : 0 < t.total)
    (ha : 0 < a ∨ 0 < b) (hc : 0 < c ∨ 0 < d)
    (sa : a < s.u ↔ 0 < b) (sc : c < s.v ↔ 0 < d)
    (tb : b < t.u ↔ 0 < a) (td : d < t.v ↔ 0 < c) :
    CanSplit PassOrTie s t a b c d ↔ Four s.total t.total a b c d ∨ Extra s.total t.total a b c d := by
  rw [weak_boundary, strict_boundary sa sc tb td, boundary_iff_four hx hy ha hc]
  constructor
  · rintro (f|⟨room|room,k⟩)
    · exact Or.inl f
    · exact Or.imp_right Or.inl (tie_test hx hy ha hc room k)
    · rw [Remainder, add_comm a, add_comm b] at k
      rcases tie_test (s := s.swap) (t := t.swap) hx hy hc ha room k with f|e
      · left
        change Four s.total t.total c d a b at f
        rw [Four, add_comm (max 0 c), add_comm (max 0 d)] at f
        rcases f with f|f|f|f
        · exact Or.inl f
        · exact Or.inr (Or.inl f)
        · exact Or.inr (Or.inr (Or.inr f))
        · exact Or.inr (Or.inr (Or.inl f))
      · exact Or.inr (Or.inr e)
  · rintro (f|h|h)
    · exact Or.inl f
    · obtain ⟨room,k⟩ := whole_tie hx hy sa tb h
      exact Or.inr ⟨Or.inl room,k⟩
    · obtain ⟨room,k⟩ := whole_tie (s := s.swap) (t := t.swap) hx hy sc td h
      rw [Remainder, add_comm c, add_comm d] at k
      exact Or.inr ⟨Or.inr room,k⟩


/-- Rejection conditions (R1) and (R2) with the thresholds already clipped. -/
def Blocked (X Y A B C D : ℝ) : Prop :=
  (X ≤ A ∧ Y ≤ B) ∨ (X ≤ C ∧ Y ≤ D) ∨
  (X ≤ min A C ∧ Y ≤ B + D) ∨ (Y ≤ min B D ∧ X ≤ A + C)

lemma failure_iff {X Y A B C D : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D) :
    ¬ (A + C < X ∨ B + D < Y ∨ (A < X ∧ D < Y) ∨ (C < X ∧ B < Y)) ↔
      Blocked X Y A B C D := by
  constructor
  · intro h
    have sx : X ≤ A + C := le_of_not_gt (fun e => h (Or.inl e))
    have sy : Y ≤ B + D := le_of_not_gt (fun e => h (Or.inr (Or.inl e)))
    have hd : X ≤ A ∨ Y ≤ D := by
      by_cases k : X ≤ A
      · exact Or.inl k
      · exact Or.inr (le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge k,e⟩)))))
    have hb : X ≤ C ∨ Y ≤ B := by
      by_cases k : X ≤ C
      · exact Or.inl k
      · exact Or.inr (le_of_not_gt (fun e => h (Or.inr (Or.inr (Or.inr ⟨lt_of_not_ge k,e⟩)))))
    rcases hd with hd|hd <;> rcases hb with hb|hb
    · exact Or.inr (Or.inr (Or.inl ⟨le_min hd hb,sy⟩))
    · exact Or.inl ⟨hd,hb⟩
    · exact Or.inr (Or.inl ⟨hb,hd⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨le_min hb hd,sx⟩))
  · unfold Blocked
    simp only [le_min_iff]
    rintro (⟨_,_⟩|⟨_,_⟩|⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩) (h|h|⟨h,k⟩|⟨h,k⟩) <;> linarith

/-! ## Observables and the original budget constraints -/

/-- Observations in the normalization of Section 2. At date 1 the
supply is (X,V), and at date 2 it is (W,Y). Agent A has incomes m,n
and agent B has incomes i,j. Prices are (q,1) and (r,1). -/
structure Data where
  q : ℝ
  r : ℝ
  X : ℝ
  V : ℝ
  W : ℝ
  Y : ℝ
  m : ℝ
  n : ℝ
  i : ℝ
  j : ℝ
  hq : 0 < q
  rise : q < r
  hX : 0 ≤ X
  hV : 0 ≤ V
  hW : 0 ≤ W
  hY : 0 ≤ Y
  hm : 0 ≤ m
  hn : 0 ≤ n
  hi : 0 ≤ i
  hj : 0 ≤ j
  balance₁ : m + i = q * X + V
  balance₂ : n + j = r * W + Y

/-- All four quantities chosen by one consumer over the two observations. -/
structure Plan where
  x : ℝ
  v : ℝ
  w : ℝ
  y : ℝ

def Budget (q r m n : ℝ) (p : Plan) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.v ∧ 0 ≤ p.w ∧ 0 ≤ p.y ∧ q * p.x + p.v = m ∧ r * p.w + p.y = n

/-- One agent passes strict WARE if at least one cross-purchase exceeds income. -/
def WARE (q r m n : ℝ) (p : Plan) : Prop :=
  n < r * p.x + p.v ∨ m < q * p.w + p.y

/-- A GARP violation is a cycle of affordable purchases with a strict arrow. -/
def GARP (q r m n : ℝ) (p : Plan) : Prop :=
  ¬ (r * p.x + p.v ≤ n ∧ q * p.w + p.y ≤ m ∧ (r * p.x + p.v < n ∨ q * p.w + p.y < m))

/-- The equilibrium condition before eliminating purchases. -/
def Rationalizes (R : ℝ → ℝ → ℝ → ℝ → Plan → Prop) (e : Data) : Prop :=
  ∃ A B, Budget e.q e.r e.m e.n A ∧ Budget e.q e.r e.i e.j B ∧
    A.x + B.x = e.X ∧ A.v + B.v = e.V ∧ A.w + B.w = e.W ∧ A.y + B.y = e.Y ∧
    R e.q e.r e.m e.n A ∧ R e.q e.r e.i e.j B

def alpha (q r m n : ℝ) := (n - m) / (r - q)
def beta (q r m n : ℝ) := (r * m - q * n) / (r - q)

lemma intersection {q r : ℝ} (h : q < r) (m n : ℝ) :
    q * alpha q r m n + beta q r m n = m ∧ r * alpha q r m n + beta q r m n = n := by
  have hn := (sub_pos.mpr h).ne'
  unfold alpha beta
  constructor <;> field_simp <;> ring

/-- The second cross-expenditure is multiplied by the positive price r.
This eliminates the division in (10). -/
lemma cross {q r m n : ℝ} (h : q < r) {p : Plan} (hp : Budget q r m n p) :
    (r * p.x + p.v - n = (r - q) * (p.x - alpha q r m n)) ∧
    (r * (q * p.w + p.y - m) = (r - q) * (p.y - beta q r m n)) := by
  obtain ⟨i,j⟩ := intersection h m n
  obtain ⟨_,_,_,_,f,g⟩ := hp
  constructor
  · linarith only [f, i, j]
  · linarith only [congrArg (fun z => q*z) g, congrArg (fun z => r*z) i,
      congrArg (fun z => q*z) j]

lemma ware_iff {q r m n : ℝ} (hq : 0 < q) (h : q < r) {p : Plan} (hp : Budget q r m n p) :
    WARE q r m n p ↔ Pass (alpha q r m n) (beta q r m n) p.x p.y := by
  obtain ⟨i,j⟩ := cross h hp
  have hr := hq.trans h
  have pos := sub_pos.mpr h
  unfold WARE Pass
  have first : n < r * p.x + p.v ↔ alpha q r m n < p.x := by
    rw [← sub_pos, i, mul_pos_iff_of_pos_left pos, sub_pos]
  have second : m < q * p.w + p.y ↔ beta q r m n < p.y := by
    rw [← sub_pos, ← mul_pos_iff_of_pos_left hr, j, mul_pos_iff_of_pos_left pos, sub_pos]
  rw [first,second]

lemma garp_iff {q r m n : ℝ} (hq : 0 < q) (h : q < r) {p : Plan} (hp : Budget q r m n p) :
    GARP q r m n p ↔ PassOrTie (alpha q r m n) (beta q r m n) p.x p.y := by
  obtain ⟨i,j⟩ := cross h hp
  have hr := (hq.trans h).ne'
  have pos := (sub_pos.mpr h).ne'
  have e₁ : r * p.x + p.v = n ↔ p.x = alpha q r m n := by
    rw [← sub_eq_zero, i, mul_eq_zero, or_iff_right pos, sub_eq_zero]
  have e₂ : q * p.w + p.y = m ↔ p.y = beta q r m n := by
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left hr, j, mul_eq_zero, or_iff_right pos, sub_eq_zero]
  unfold PassOrTie
  rw [← ware_iff hq h hp, ← e₁, ← e₂]
  unfold GARP WARE
  constructor
  · intro ok
    by_cases px : n < r * p.x + p.v
    · exact Or.inl (Or.inl px)
    by_cases py : m < q * p.w + p.y
    · exact Or.inl (Or.inr py)
    have hx := le_of_not_gt px
    have hy := le_of_not_gt py
    exact Or.inr ⟨le_antisymm hx (le_of_not_gt (fun f => ok ⟨hx,hy,Or.inl f⟩)),
      le_antisymm hy (le_of_not_gt (fun f => ok ⟨hx,hy,Or.inr f⟩))⟩
  · rintro ((f|f)|⟨f,g⟩) ⟨a,b,c⟩
    · exact not_lt_of_ge a f
    · exact not_lt_of_ge b f
    · rcases c with c|c <;> linarith


lemma budget_caps {q r m n : ℝ} (hq : 0 < q) (h : q < r) {p : Plan}
    (hp : Budget q r m n p) : p.x ≤ m / q ∧ p.y ≤ n := by
  obtain ⟨_,v,w,_,f,g⟩ := hp
  constructor
  · rw [le_div_iff₀ hq]
    linarith only [v,f]
  · linarith only [g, mul_nonneg (hq.trans h).le w]

/-- Recover both other quantities by exhausting the two budgets. -/
def completePlan (q r m n x y : ℝ) : Plan := ⟨x, m - q*x, (n-y)/r, y⟩

lemma budget_complete {q r m n x y : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hx : 0 ≤ x) (h : x ≤ m / q) (hy : 0 ≤ y) (k : y ≤ n) :
    Budget q r m n (completePlan q r m n x y) := by
  rw [le_div_iff₀ hq] at h
  refine ⟨hx, sub_nonneg.mpr (by linarith only [h]), div_nonneg (sub_nonneg.mpr k) hr.le,
    hy, ?_, ?_⟩
  · simp [completePlan]
  · simp [completePlan, mul_div_cancel₀ _ hr.ne']

lemma caps {q r m n : ℝ} (hq : 0 < q) (h : q < r) :
    (alpha q r m n < m / q ↔ 0 < beta q r m n) ∧
    (beta q r m n < n ↔ 0 < alpha q r m n) := by
  obtain ⟨i,j⟩ := intersection h m n
  constructor
  · rw [lt_div_iff₀ hq]
    constructor <;> intro k <;> linarith only [i,k]
  · rw [← mul_pos_iff_of_pos_left (hq.trans h)]
    constructor <;> intro k <;> linarith only [j,k]

lemma some_coordinate_pos {q r m n : ℝ} (hq : 0 < q) (h : q < r) (hm : 0 < m) :
    0 < alpha q r m n ∨ 0 < beta q r m n := by
  by_cases k : 0 < alpha q r m n
  · exact Or.inl k
  · exact Or.inr ((caps hq h).1.mp ((le_of_not_gt k).trans_lt (div_pos hm hq)))

namespace Data

variable (e : Data)

def a := alpha e.q e.r e.m e.n
def b := beta e.q e.r e.m e.n
def c := alpha e.q e.r e.i e.j
def d := beta e.q e.r e.i e.j

def first : Row where
  total := e.X
  u := e.m / e.q
  v := e.i / e.q
  nonneg := e.hX
  hu := div_nonneg e.hm e.hq.le
  hv := div_nonneg e.hi e.hq.le
  cover := by
    rw [← add_div, le_div_iff₀ e.hq]
    linarith only [e.balance₁, e.hV]

def second : Row where
  total := e.Y
  u := e.n
  v := e.j
  nonneg := e.hY
  hu := e.hn
  hv := e.hj
  cover := by linarith only [e.balance₂, mul_nonneg (e.hq.trans e.rise).le e.hW]

/-- Eliminating the expensive goods is exact for every individual criterion
which reduces to a condition on the two cheap purchases. -/
theorem eliminate {R : ℝ → ℝ → ℝ → ℝ → Plan → Prop} {K : ℝ → ℝ → ℝ → ℝ → Prop}
    (iffK : ∀ {m n p}, Budget e.q e.r m n p →
      (R e.q e.r m n p ↔ K (alpha e.q e.r m n) (beta e.q e.r m n) p.x p.y)) :
    Rationalizes R e ↔ CanSplit K e.first e.second e.a e.b e.c e.d := by
  constructor
  · rintro ⟨A,B,h,k,x,_,_,y,o,p⟩
    have h₁ := budget_caps e.hq e.rise h
    have h₂ := budget_caps e.hq e.rise k
    exact ⟨A.x,B.x,A.y,B.y,⟨h.1,h₁.1,k.1,h₂.1,x⟩,
      ⟨h.2.2.2.1,h₁.2,k.2.2.2.1,h₂.2,y⟩,(iffK h).mp o,(iffK k).mp p⟩
  · rintro ⟨x,z,y,w,h,k,o,p⟩
    have hr := e.hq.trans e.rise
    have h₁ := budget_complete (m := e.m) (n := e.n) e.hq hr h.1 h.2.1 k.1 k.2.1
    have h₂ := budget_complete (m := e.i) (n := e.j) e.hq hr h.2.2.1 h.2.2.2.1 k.2.2.1 k.2.2.2.1
    refine ⟨_,_,h₁,h₂,h.2.2.2.2,?_,?_,k.2.2.2.2,(iffK h₁).mpr o,(iffK h₂).mpr p⟩
    · change e.m - e.q*x + (e.i - e.q*z) = e.V
      have eq : x + z = e.X := h.2.2.2.2
      linarith only [e.balance₁,congrArg (fun u => e.q*u) eq]
    · change (e.n-y)/e.r + (e.j-w)/e.r = e.W
      rw [← add_div,div_eq_iff hr.ne']
      have eq : y + w = e.Y := k.2.2.2.2
      linarith only [e.balance₂,eq]

theorem ware_splits : Rationalizes WARE e ↔ CanSplit Pass e.first e.second e.a e.b e.c e.d :=
  e.eliminate (fun hp => ware_iff e.hq e.rise hp)

theorem garp_splits : Rationalizes GARP e ↔ CanSplit PassOrTie e.first e.second e.a e.b e.c e.d :=
  e.eliminate (fun hp => garp_iff e.hq e.rise hp)


/-- Componentwise containment of the intersection in both aggregate bundles. -/
def Within (u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u ≤ e.X ∧ v ≤ e.V ∧ u ≤ e.W ∧ v ≤ e.Y

lemma within_iff {q r X V W Y m n i j u v : ℝ}
    (hq : 0 < q) (hr : 0 < r)
    (bal : m + i = q * X + V) (bal' : n + j = r * W + Y)
    (e₁ : q * u + v = m) (e₂ : r * u + v = n) :
    ((0 ≤ u ∧ u ≤ m / q ∧ 0 ≤ X - u ∧ X - u ≤ i / q ∧ u + (X - u) = X) ∧
     (0 ≤ v ∧ v ≤ n ∧ 0 ≤ Y - v ∧ Y - v ≤ j ∧ v + (Y - v) = Y)) ↔
    (0 ≤ u ∧ 0 ≤ v ∧ u ≤ X ∧ v ≤ V ∧ u ≤ W ∧ v ≤ Y) := by
  rw [le_div_iff₀ hq, le_div_iff₀ hq]
  constructor
  · rintro ⟨⟨hu,_,xu,iv,_⟩,hv,_,yv,jw,_⟩
    refine ⟨hu,hv,sub_nonneg.mp xu,?_,?_,sub_nonneg.mp yv⟩
    · linarith only [bal,e₁,iv]
    · by_contra hu
      linarith only [bal',e₂,jw,mul_lt_mul_of_pos_left (lt_of_not_ge hu) hr]
  · rintro ⟨hu,hv,xu,vv,uw,vy⟩
    refine ⟨⟨hu,?_,sub_nonneg.mpr xu,?_,by ring⟩,hv,?_,sub_nonneg.mpr vy,?_,by ring⟩
    · linarith only [hv,e₁]
    · linarith only [bal,e₁,vv]
    · linarith only [e₂,mul_nonneg hr.le hu]
    · linarith only [bal',e₂,mul_le_mul_of_nonneg_left uw hr.le]

theorem tieA : TieRoom e.first e.second e.a e.b ↔ e.Within e.a e.b := by
  obtain ⟨u,v⟩ := intersection e.rise e.m e.n
  exact within_iff e.hq (e.hq.trans e.rise) e.balance₁ e.balance₂ u v

theorem tieB : TieRoom e.first.swap e.second.swap e.c e.d ↔ e.Within e.c e.d := by
  obtain ⟨u,v⟩ := intersection e.rise e.i e.j
  exact within_iff e.hq (e.hq.trans e.rise) ((add_comm _ _).trans e.balance₁)
    ((add_comm _ _).trans e.balance₂) u v

/-- Section 3.2, including zero incomes and zero aggregate quantities. -/
theorem strict_nonnegative : Rationalizes WARE e ↔ Boundary e.X e.Y e.a e.b e.c e.d := by
  obtain ⟨sa,tb⟩ := caps (m := e.m) (n := e.n) e.hq e.rise
  obtain ⟨sc,td⟩ := caps (m := e.i) (n := e.j) e.hq e.rise
  exact e.ware_splits.trans (strict_boundary (s := e.first) (t := e.second) sa sc tb td)

/-- Section 3.2, the additional GARP alternative with nonnegative data. -/
theorem garp_nonnegative : Rationalizes GARP e ↔
    Boundary e.X e.Y e.a e.b e.c e.d ∨
    ((e.Within e.a e.b ∨ e.Within e.c e.d) ∧ Remainder e.X e.Y e.a e.b e.c e.d) := by
  rw [e.garp_splits, weak_boundary, e.tieA, e.tieB, ← e.ware_splits, e.strict_nonnegative]
  rfl

/-- Positivity in the statement of Theorem 1. -/
def Positive : Prop :=
  0 < e.X ∧ 0 < e.V ∧ 0 < e.W ∧ 0 < e.Y ∧ 0 < e.m ∧ 0 < e.n ∧ 0 < e.i ∧ 0 < e.j

/-- Theorem 1, strict WARE and GARP, for the observed budgets. -/
theorem theorem1 (h : e.Positive) :
    (Rationalizes WARE e ↔ Four e.X e.Y e.a e.b e.c e.d) ∧
    (Rationalizes GARP e ↔ Four e.X e.Y e.a e.b e.c e.d ∨ Extra e.X e.Y e.a e.b e.c e.d) := by
  obtain ⟨hx,_,_,hy,hm,_,hi,_⟩ := h
  have ha := some_coordinate_pos (n := e.n) e.hq e.rise hm
  have hc := some_coordinate_pos (n := e.j) e.hq e.rise hi
  obtain ⟨sa,tb⟩ := caps (m := e.m) (n := e.n) e.hq e.rise
  obtain ⟨sc,td⟩ := caps (m := e.i) (n := e.j) e.hq e.rise
  exact ⟨e.strict_nonnegative.trans (boundary_iff_four hx hy ha hc),
    e.garp_splits.trans (weak_four (s := e.first) (t := e.second) hx hy ha hc sa sc tb td)⟩

/-- Corollary 1, individual or joint blocking. -/
theorem corollary1 (h : e.Positive) :
    ¬ Rationalizes WARE e ↔
    Blocked e.X e.Y (max 0 e.a) (max 0 e.b) (max 0 e.c) (max 0 e.d) := by
  rw [(e.theorem1 h).1]
  exact failure_iff (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

end Data
end
end Equilibrium.TwoDates

/-! ## Link with the graph and the underlying utility maximization problem -/

namespace Equilibrium.TwoDates.Data
noncomputable section

variable (e : Data)

/-- The same observables in the general formulation of Theorem 2. -/
def market : Market Bool where
  q := fun t => if t then e.r else e.q
  A := fun t => if t then e.n else e.m
  B := fun t => if t then e.j else e.i
  W := fun t => if t then e.W else e.X
  V := fun t => if t then e.Y else e.V
  pos := by intro t; cases t; exact e.hq; exact e.hq.trans e.rise
  balance := by intro t; cases t; exact e.balance₁; exact e.balance₂

def pack (x : Bool → Bundle) : Plan :=
  ⟨(x false).1,(x false).2,(x true).1,(x true).2⟩

def sequenceOf (p : Plan) : Bool → Bundle
  | false => (p.x,p.v)
  | true => (p.w,p.y)

lemma two_cycle {m n : ℝ} (x : Bool → Bundle)
    (h : Budget e.q e.r m n (pack x)) :
    Equilibrium.GARP (fun i j => e.market.D.cost i (x j)) ↔
    TwoDates.GARP e.q e.r m n (pack x) := by
  rw [Pairs.garp_iff_pairwise (c := fun i j => e.market.D.cost i (x j)) e.market.q (fun i => (x i).1) (fun i => (x i).2) (fun _ _ => rfl)]
  have p := h.2.2.2.2.1
  have q := h.2.2.2.2.2
  have eq :
      PairwiseGARP (fun i j => e.market.D.cost i (x j)) ↔
      ((e.q*(pack x).w + (pack x).y ≤ m → n ≤ e.r*(pack x).x + (pack x).v) ∧
       (e.r*(pack x).x + (pack x).v ≤ n → m ≤ e.q*(pack x).w + (pack x).y)) := by
    rw [← p,← q]
    simp [PairwiseGARP,Bool.forall_bool,Market.D,twoBudgets,market,pack]
  rw [eq,TwoDates.GARP]
  constructor
  · rintro ⟨f,g⟩ ⟨a,b,c|c⟩
    · exact not_lt_of_ge (f b) c
    · exact not_lt_of_ge (g a) c
  · intro h
    exact ⟨fun a => le_of_not_gt (fun b => h ⟨b.le,a,Or.inl b⟩),
      fun a => le_of_not_gt (fun b => h ⟨a,b.le,Or.inr b⟩)⟩

/-- On two dates the graph from Section 3.3 and the two-agent expenditure
test are equivalent. All eight quantities are recovered in both directions. -/
theorem graph_iff : e.market.lines.graph.accepts ↔ Rationalizes TwoDates.GARP e := by
  rw [Market.graph_iff_garp]
  constructor
  · rintro ⟨x,y,h,r,s⟩
    obtain ⟨hx,hy,m,i,X,V⟩ := h false
    obtain ⟨hx',hy',n,j,W,Y⟩ := h true
    have a : Budget e.q e.r e.m e.n (pack x) := ⟨hx.1,hx.2,hx'.1,hx'.2,m,n⟩
    have b : Budget e.q e.r e.i e.j (pack y) := ⟨hy.1,hy.2,hy'.1,hy'.2,i,j⟩
    exact ⟨pack x,pack y,a,b,X,V,W,Y,(e.two_cycle x a).mp r,(e.two_cycle y b).mp s⟩
  · rintro ⟨x,y,a,b,X,V,W,Y,r,s⟩
    refine ⟨sequenceOf x,sequenceOf y,?_,(e.two_cycle (sequenceOf x) (m := e.m) (n := e.n) a).mpr r,
      (e.two_cycle (sequenceOf y) (m := e.i) (n := e.j) b).mpr s⟩
    intro t
    cases t
    · exact ⟨⟨a.1,a.2.1⟩,⟨b.1,b.2.1⟩,a.2.2.2.2.1,b.2.2.2.2.1,X,V⟩
    · exact ⟨⟨a.2.2.1,a.2.2.2.1⟩,⟨b.2.2.1,b.2.2.2.1⟩,a.2.2.2.2.2,b.2.2.2.2.2,W,Y⟩

/-- Theorem 1 for unrestricted utility, now stated with continuous, strictly
increasing concave utility functions and utility maximization. -/
theorem theorem1_utility (h : e.Positive) :
    e.market.equilibrium ↔ Four e.X e.Y e.a e.b e.c e.d ∨ Extra e.X e.Y e.a e.b e.c e.d :=
  e.market.theorem2.symm.trans (e.graph_iff.trans (e.theorem1 h).2)

/-- The same economic statement when incomes or supplies can vanish. -/
theorem nonnegative_utility :
    e.market.equilibrium ↔ Boundary e.X e.Y e.a e.b e.c e.d ∨
    ((e.Within e.a e.b ∨ e.Within e.c e.d) ∧ Remainder e.X e.Y e.a e.b e.c e.d) :=
  e.market.theorem2.symm.trans (e.graph_iff.trans e.garp_nonnegative)

end
end Equilibrium.TwoDates.Data

