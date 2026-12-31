import Equilibrium.ThreeGoods

import Equilibrium.CertificateSize

/-!
# Appendix K. Rational observations for the finite verifier

Use the physical permutation and ranking from ThreeGoods.lean. The formulas
below evaluate the resulting prices, supplies, incomes and weights directly
in ℚ. The conversion preserves all budget and utility comparisons.
-/

namespace Equilibrium.Reductions.K.More.Encoded
noncomputable section
open CommonBeliefs Certificates
variable {X C H L : Type}

def premium (i : Pos) : ℚ := if i = .a then 101/100 else 1
def baseIncome : K.Row → ℚ
  | .o => 35/2
  | .m => 63
  | .b => 71
  | .a => 311

def units : Class → Pos → ℚ
  | .u, .a => 11
  | .u, _ => 4
  | .e, .a => 42
  | .e, _ => 20
  | .g, .a => 202
  | .g, _ => 80
  | .spare, _ => 400

private theorem units_cast (c : Class) (j : Pos) :
    (units c j : ℝ) = total c j := by cases c <;> cases j <;> norm_num [units,total]
private theorem income_cast (r : K.Row) :
    (baseIncome r : ℝ) = income r := by cases r <;> norm_num [baseIncome,income]
private theorem premium_cast (i : Pos) :
    (premium i : ℝ) = mark i := by unfold premium mark; split <;> norm_num

variable [Fintype X] [Fintype C] (F : C → Pos → X)

def untaxed (t : Node X C) : Pos ⊕ L → ℚ
  | .inl i =>
    let j := (physical F t).symm i
    premium j * 1000 ^ rank (sector F t j)
  | .inr _ => 1000 ^ (Fintype.card (Sector X C)+1)

def original (t : Node X C) : Pos ⊕ L → ℚ
  | .inl i =>
    let j := (physical F t).symm i
    units (kind (sector F t j)) j / (premium j * 1000 ^ rank (sector F t j))
  | .inr _ => 40 / 1000 ^ (Fintype.card (Sector X C)+1)

theorem untaxed_cast (t : Node X C) (i : Pos ⊕ L) :
    (untaxed F t i : ℝ) = raw F (powers rank) (top X C) t i := by
  cases i <;> simp only [untaxed,raw,price,priceAt,div_mul_cancel₀ _ (income_pos _).ne',
    powers,top,Rat.cast_mul,Rat.cast_pow,premium_cast] <;> norm_num

theorem original_cast (t : Node X C) (i : Pos ⊕ L) :
    (original F t i : ℝ) = stock F (powers rank) (top X C) t i := by
  cases i <;> simp only [original,stock,supply,supplyAt,powers,top,Rat.cast_mul,
    Rat.cast_div,Rat.cast_pow,premium_cast,units_cast] <;> norm_num

variable [Fintype H] [Fintype L]

def full (L : Type) [Fintype L] (t : Node X C) : ℚ :=
  baseIncome (row t) + Fintype.card L * 20

def tiny (H L : Type) [Fintype H] [Fintype L] : ℚ :=
  1 / (100*(Fintype.card H + 2 : ℚ)*Fintype.card (Pos ⊕ L))

def prices (t : Node X C) (i : Pos ⊕ L) := untaxed F t i / full L t

def supplies (H : Type) [Fintype H] (t : Node X C) (i : Pos ⊕ L) :=
  original F t i + Fintype.card H * (tiny H L / untaxed F t i)

def incomes (L : Type) [Fintype L] (h : Bool ⊕ H) (t : Node X C) : ℚ :=
  match h with
  | .inl _ => 1
  | .inr _ => Fintype.card (Pos ⊕ L) * tiny H L / full L t

def weights (eu : Bool) (_t : Node X C) (_i : Pos ⊕ L) : ℚ :=
  if eu then 1 / Fintype.card (Pos ⊕ L) else 1

omit [Fintype X] [Fintype C] in
private theorem full_cast (t : Node X C) :
    (full L t : ℝ) = budgetAt L t := by
  simp [full,budgetAt,income_cast]

private theorem tiny_cast : (tiny H L : ℝ) = ε H L := by
  simp [tiny,ε]

theorem prices_cast (t : Node X C) (i : Pos ⊕ L) :
    (prices F t i : ℝ) = newPrice F (powers rank) (top X C) t i := by
  simp only [prices,newPrice,Rat.cast_div,untaxed_cast,full_cast]

theorem supplies_cast (t : Node X C) (i : Pos ⊕ L) :
    (supplies F H t i : ℝ) = supplyAll H F (powers rank) (top X C) t i := by
  simp only [supplies,supplyAll,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_div,original_cast,tiny_cast,untaxed_cast]

omit [Fintype X] [Fintype C] in
theorem incomes_cast (h : Bool ⊕ H) (t : Node X C) :
    (incomes L h t : ℝ) = wealth L t h := by
  cases h <;> simp [incomes,wealth,tiny_cast,full_cast]

theorem price_pos_q (t : Node X C) (i : Pos ⊕ L) : 0 < prices F t i := by
  have h : 0 < (prices F t i : ℝ) := by
    rw [prices_cast]
    exact price_pos_all (fun _ => pow_pos (by norm_num) _) top_pos _ _
  exact_mod_cast h

omit [Fintype X] [Fintype C] in
theorem weights_pos (eu : Bool) (t : Node X C) (i : Pos ⊕ L) : 0 < weights eu t i := by
  have hc : 0 < Fintype.card (Pos ⊕ L) := by
    rw [Fintype.card_sum,Reduction.pos_card]
    omega
  unfold weights
  split <;> positivity


private theorem relax {u : ℝ → ℝ} (h : Bernoulli u) : IncreasingConcave u :=
  ⟨h.1,h.2.1,h.2.2.concaveOn⟩

private theorem index_iff {T S : Type} [Fintype S] [Nonempty S] (p π : T → S → ℚ)
    (eu strict : Bool) (x : T → S → ℝ) :
    Individual p π eu strict x ↔
      ∃ u : S → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧
        (strict = true → ∀ i, Bernoulli (u i)) ∧ (eu = true → ∀ i j, u i = u j) ∧
        ∀ t, Optimal (reals p t) (reals π t) (x t) u := by
  let j := Classical.arbitrary S
  cases eu <;> cases strict
  · simp [Individual]
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨u,fun i => relax (h i),fun _ => h,by simp,ho⟩
    · rintro ⟨u,_,h,_,ho⟩
      exact ⟨u,h rfl,ho⟩
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨fun _ => u,fun _ => h,by simp,fun _ _ _ => rfl,ho⟩
    · rintro ⟨u,h,_,he,ho⟩
      have eq : (fun _ : S => u j) = u := funext (he rfl j)
      exact ⟨u j,h j,by rw [eq]; exact ho⟩
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨fun _ => u,fun _ => relax h,fun _ _ => h,fun _ _ _ => rfl,ho⟩
    · rintro ⟨u,_,h,he,ho⟩
      have eq : (fun _ : S => u j) = u := funext (he rfl j)
      exact ⟨u j,h rfl j,by rw [eq]; exact ho⟩

def priceWeight (L : Type) [Fintype L] (eu : Bool) : ℝ :=
  if eu then 1 / Fintype.card (Pos ⊕ L) else 1

omit [Fintype X] [Fintype C] in
private theorem weights_cast (eu : Bool) (t : Node X C) :
    reals (weights eu) t = fun _ : Pos ⊕ L => priceWeight L eu := by
  funext i
  cases eu <;> simp [reals,weights,priceWeight]

private theorem table_cast (t : Node X C) :
    reals (prices F) t =
      newPrice F (powers rank) (top X C) t (L := L) :=
  funext (prices_cast F t)

def accepts (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool) : Prop :=
  Certificates.Separable (prices F (L:=L)) (supplies F H)
    (incomes (H:=H) L) (weights eu) eu strict

theorem accepts_iff (eu strict : Bool) :
    accepts F H L eu strict ↔ Rationalized H L F (powers rank) (top X C)
      (priceWeight L eu) (eu = true) (strict = true) := by
  letI : Nonempty (Pos ⊕ L) := ⟨.inl .a⟩
  unfold accepts Certificates.Separable Rationalized
  apply exists_congr
  intro x
  have eq (t : Node X C) : reals (supplies F H) t =
      supplyAll H F (powers rank) (top X C) t (L := L) := funext (supplies_cast F t)
  simp only [Clears,Budget,index_iff,table_cast,eq,incomes_cast,weights_cast,and_assoc]

variable (G : C → Pos → X × Bool)

/-- One common reduction for all four combinations of utility assumptions. -/
theorem signed_iff (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool) :
    accepts (Reduction.mono G) H L eu strict ↔ Selection.ThreeSAT G := by
  rw [accepts_iff]
  cases eu
  · simpa [priceWeight] using (signed_to_additive (H:=H) (L:=L) (strict:=strict=true) G)
  · simpa [priceWeight] using
      (signed_to_expected_utility (H:=H) (L:=L) (strict:=strict=true) G)

theorem signed_verifier (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool) :
    Selection.ThreeSAT G ↔ ∃ b, verifies
      (sepTable (prices (Reduction.mono G) (L:=L)) (supplies (Reduction.mono G) H)
        (some (incomes (H:=H) L)) (weights eu) eu strict) b := by
  rw [← signed_iff G H L eu strict]
  exact separable_iff _ _ _ _ eu strict (price_pos_q _ ) (weights_pos eu)


/-! ## Size of the rational output -/

private theorem mul_width {a b : ℚ} {k l : ℕ} (p : Width k a) (q : Width l b) :
    Width (k+(1+l)) (a*b) := by
  simpa only [one_div,div_inv_eq_mul] using p.div ((Width.one (d:=1) le_rfl).div q)

private theorem add_width {a b : ℚ} {k l : ℕ} (p : Width k a) (q : Width l b) :
    Width (k+(1+l+1)+1) (a+b) := by
  simpa only [zero_sub,sub_neg_eq_add] using p.sub ((Width.zero (d:=1) le_rfl).sub q)

private theorem width_nat (a : ℕ) {k : ℕ} (h : a < k) : Width k a := by
  have ha := h.trans Nat.lt_two_pow_self
  have hk : 1 < 2^k := by
    have := (Nat.zero_le a).trans_lt h
    exact lt_of_le_of_lt (by omega : 1 ≤ k) Nat.lt_two_pow_self
  refine ⟨a,1,by norm_num,?_,?_,?_⟩
  · simpa using ha
  · simpa using hk
  · simp

private theorem width_pow (a : ℕ) {k : ℕ} (h : 10*a < k) :
    Width k ((1000:ℚ)^a) := by
  have hs : (1000:ℕ)^a < 2^k := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 1000 ≤ 2^10) _)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide) h
  have hk : 1 < 2^k := (Nat.one_le_pow _ _ (by decide : 0 < 1000)).trans_lt hs
  refine ⟨↑((1000:ℕ)^a),1,by norm_num,?_,?_,?_⟩
  · simpa only [Int.natAbs_natCast] using hs
  · simpa using hk
  · simp

private theorem width_premium (j : Pos) : Width 10 (premium j) := by
  unfold premium
  split
  · exact ⟨101,100,by decide,by decide,by decide,by norm_num⟩
  · exact Width.one (by decide)

private theorem width_units (c : Class) (j : Pos) : Width 10 (units c j) := by
  cases c <;> cases j <;> simp only [units]
  · exact ⟨11,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨4,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨4,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨42,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨20,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨20,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨202,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨80,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨80,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨400,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨400,1,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨400,1,by decide,by decide,by decide,by norm_num⟩

private theorem width_income (r : K.Row) : Width 10 (baseIncome r) := by
  cases r
  · exact ⟨35,2,by decide,by decide,by decide,by norm_num [baseIncome]⟩
  · exact ⟨63,1,by decide,by decide,by decide,by norm_num [baseIncome]⟩
  · exact ⟨71,1,by decide,by decide,by decide,by norm_num [baseIncome]⟩
  · exact ⟨311,1,by decide,by decide,by decide,by norm_num [baseIncome]⟩

private theorem sector_count :
    Fintype.card (Sector X C) ≤ 19*Fintype.card X + 3*Fintype.card C := by
  have pa : Fintype.card Pair = 5 := by decide
  have au : Fintype.card Aux = 4 := by decide
  apply le_trans (Fintype.card_le_of_surjective nameSector named)
  simp [SectorCode,Fintype.card_sum,Fintype.card_prod,pa,au,Reduction.pos_card]
  omega

def baseWidth (v c h l : ℕ) := 16+h+l+10*(19*v+3*c+1)
def digits (v c h l : ℕ) := 16 * (baseWidth v c h l + 1)


set_option maxHeartbeats 800000 in
theorem widths (H L : Type) [Fintype H] [Fintype L] (eu : Bool) :
    let d := digits (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    InputWidth d (prices F (L:=L)) ∧ InputWidth d (supplies F H (L:=L)) ∧
    InputWidth d (incomes (X:=X) (C:=C) (H:=H) L) ∧
    InputWidth d (weights (X:=X) (C:=C) (L:=L) eu) := by
  intro d
  let k := baseWidth (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
  have dk : d = 16*(k+1) := rfl
  have large : 10 ≤ k := by unfold k baseWidth; omega
  have hcount : Fintype.card H < k := by unfold k baseWidth; omega
  have lcount : Fintype.card L < k := by unfold k baseWidth; omega
  have ncount : Fintype.card (Pos ⊕ L) < k := by
    rw [Fintype.card_sum,Reduction.pos_card]
    unfold k baseWidth
    omega
  have sector : 10*(Fintype.card (Sector X C)+1) < k := by
    have := sector_count (X:=X) (C:=C)
    unfold k baseWidth
    omega
  have pow (g : Sector X C) : Width k ((1000:ℚ)^rank g) :=
    width_pow _ (by have u : rank g ≤ Fintype.card (Sector X C) :=
                      (Fintype.equivFin _ g).isLt
                    omega)
  have untaxedW (t : Node X C) (i : Pos ⊕ L) : Width (2*k+1) (untaxed F t i) := by
    cases i
    · simp only [untaxed]
      exact (mul_width (width_premium _) (pow _)).mono (by omega)
    · exact (width_pow _ sector).mono (by omega)
  have stockW (t : Node X C) (i : Pos ⊕ L) : Width (3*k+1) (original F t i) := by
    cases i
    · simp only [original]
      exact ((width_units _ _).div (mul_width (width_premium _) (pow _))).mono (by omega)
    · have h : Width 10 40 := ⟨40,1,by decide,by decide,by decide,by norm_num⟩
      exact (h.div (width_pow _ sector)).mono (by omega)
  have budget (t : Node X C) : Width (3*k+4) (full L t) := by
    have h : Width 10 20 := ⟨20,1,by decide,by decide,by decide,by norm_num⟩
    exact (add_width (width_income _) (mul_width (width_nat _ lcount) h)).mono (by omega)
  have n := width_nat _ ncount
  have h := width_nat _ hcount
  have one := Width.one (d:=k) (by omega)
  have epsilon : Width (5*k+5) (tiny H L) := by
    have cent : Width 10 100 := ⟨100,1,by decide,by decide,by decide,by norm_num⟩
    have two : Width 10 2 := ⟨2,1,by decide,by decide,by decide,by norm_num⟩
    exact (one.div (mul_width (mul_width cent (add_width h two)) n)).mono (by omega)
  refine ⟨fun t i => ((untaxedW t i).div (budget t)).mono (by omega),?_,?_,?_⟩
  · intro t i
    exact (add_width (stockW t i) (mul_width h (epsilon.div (untaxedW t i)))).mono (by omega)
  · intro a t
    cases a
    · exact one.mono (by omega)
    · exact ((mul_width n epsilon).div (budget t)).mono (by omega)
  · intro t i
    unfold weights
    split
    · exact (one.div n).mono (by omega)
    · exact one.mono (by omega)


theorem supplies_pos (H : Type) [Fintype H] (t : Node X C) (i : Pos ⊕ L) :
    0 < supplies F H t i := by
  have h : 0 < (supplies F H t i : ℝ) := by
    rw [supplies_cast]
    exact supply_pos H (fun _ => pow_pos (by norm_num) _) top_pos _ _
  exact_mod_cast h

omit [Fintype X] [Fintype C] in
theorem incomes_pos (h : Bool ⊕ H) (t : Node X C) : 0 < incomes L h t := by
  have hh : 0 < (incomes L h t : ℝ) := by rw [incomes_cast]; exact wealth_pos _ _ _
  exact_mod_cast hh

omit [Fintype X] [Fintype C] in
theorem unit_income (h : Bool ⊕ Empty) (t : Node X C) : incomes L h t = 1 := by
  cases h with
  | inl _ => rfl
  | inr e => exact e.elim

def signedDigits (v c h l : ℕ) := digits ((v+c+1)*2) (c*2+(v+c+1)) h l
def signedDates (v c : ℕ) := 17*((v+c+1)*2)+6*(c*2+(v+c+1))
abbrev Dates (X C : Type) := Node (Reduction.Copy X C) (Reduction.Row X C)

theorem signed_dates : Fintype.card (Dates X C) ≤ signedDates (Fintype.card X) (Fintype.card C) := by
  simpa only [Dates,signedDates,Reduction.Copy,Reduction.Row,Reduction.Atom,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_option,Fintype.card_bool] using
    (K.size (X:=Reduction.Copy X C) (C:=Reduction.Row X C)).1

theorem signed_widths (H L : Type) [Fintype H] [Fintype L] (eu : Bool) :
    let d := signedDigits (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    InputWidth d (prices (Reduction.mono G) (L:=L)) ∧ InputWidth d (supplies (Reduction.mono G) H (L:=L)) ∧
    InputWidth d (incomes (X:=Reduction.Copy X C) (C:=Reduction.Row X C) (H:=H) L) ∧
    InputWidth d (weights (X:=Reduction.Copy X C) (C:=Reduction.Row X C) (L:=L) eu) := by
  simpa only [signedDigits, Reduction.Copy,Reduction.Row,Reduction.Atom,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_option,Fintype.card_bool] using widths (Reduction.mono G) H L eu

theorem lp_width (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool)
    (b : SepRows (Bool ⊕ H) (Dates X C) (Pos ⊕ L) → Bool) :
    let d := signedDigits (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    (compile (sepTable (prices (Reduction.mono G) (L:=L)) (supplies (Reduction.mono G) H)
      (some (incomes (H:=H) L)) (weights eu) eu strict) b).Fits (4*d+1) := by
  intro d
  have hd : 1 ≤ d := by unfold d signedDigits digits; omega
  obtain ⟨hp,hw,hm,hπ⟩ := signed_widths G H L eu
  exact sep_width hd hp hw (by rintro _ h; cases h; exact hm) hπ eu strict b

/-- Linear bound on all dimensions and magnitudes for the signed construction. -/
def bound (v c h l : ℕ) := signedDates v c + (2+h) + (3+l) + signedDigits v c h l

/-- Fixed-width payload for prices, stocks, weights and incomes. Each entry
uses two signed integers of width d+1, counting the sign bit. -/
theorem payload_bound :
    let n := bound (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    let d := signedDigits (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    Fintype.card (Dates X C) * (3 * Fintype.card (Pos ⊕ L) + Fintype.card (Bool ⊕ H)) *
      (2*(d+1)) ≤ 6*n^3 := by
  intro n d
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,Reduction.pos_card]
  have ht : Fintype.card (Dates X C) ≤ n := signed_dates.trans (by unfold n bound; omega)
  have hw : 3*(3+Fintype.card L)+(2+Fintype.card H) ≤ 3*n := by unfold n bound; omega
  have hd : 2*(d+1) ≤ 2*n := by unfold n bound d; omega
  calc
    _ ≤ n*(3*n)*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul ht hw) hd
    _ = _ := by ring

theorem packet_bound :
    let n := bound (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    let d := signedDigits (Fintype.card X) (Fintype.card C) (Fintype.card H) (Fintype.card L)
    let r := Fintype.card (SepRows (Bool ⊕ H) (Dates X C) (Pos ⊕ L))
    let l := Fintype.card (Var (Bool ⊕ H) (Dates X C) (Pos ⊕ L))
    r ≤ 5*n^5 ∧ packetBits r l (4*d+1) ≤ 533*n^9 := by
  intro n d r l
  obtain ⟨eqr,eql⟩ := sep_size (Bool ⊕ H) (Dates X C) (Pos ⊕ L)
  unfold r l
  rw [eqr,eql,Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,Reduction.pos_card]
  have ht : Fintype.card (Dates X C) ≤ n := signed_dates.trans (by unfold n bound; omega)
  have hh : 2+Fintype.card H ≤ n := by unfold n bound; omega
  have hs : 3+Fintype.card L ≤ n := by unfold n bound; omega
  have hd : d ≤ n := by unfold n bound d; omega
  exact polynomial_packet (by omega) hh ht hs hd le_rfl (.inr rfl)

end
end Equilibrium.Reductions.K.More.Encoded
