import Equilibrium.CertificateSize
import Equilibrium.Prices

/-!
# Theorems 4 and 5, common rational instance for both verifiers

Translate the three local slots at every observation into the permanent
consumer labels before writing incomes. Additional consumers are indexed
by E. All prices, aggregate supplies and incomes are defined from the
signed input and dimensions, independently of any satisfying assignment.
-/

namespace Equilibrium.ThreeAgents.Verifier

noncomputable section
open Expanded CommonBeliefs Certificates
variable {X C : Type} (F : Formula X C)

def permutation (t : Date X C) : Person ≃ Person := Equiv.ofBijective _ (assignment F t)

def price (t : Date X C) (i : Bool) : ℚ := if i then 1 else if cl t then 10 else 2
def delta : Date X C → ℚ
  | .inl _ => -1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def weights (eu : Bool) (_t : Date X C) (_i : Bool) : ℚ :=
  if eu then 1/2 else 1

theorem price_pos (t : Date X C) (g : Bool) : 0 < price t g := by
  unfold price
  split_ifs <;> norm_num

theorem weights_pos (eu : Bool) (t : Date X C) (g : Bool) : 0 < weights eu t g := by
  cases eu <;> norm_num [weights]

theorem bool_sum (f : Bool → ℝ) : ∑ b, f b = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp

theorem bill_eq (t : Date X C) (x : Bundle) : (∑ i, reals price t i * x i) = cost t x := by
  rw [bool_sum]
  cases h : cl t <;> norm_num [price,reals,q,cost,h]

variable [Fintype X] [Fintype C]
def basic (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => 0
  | some l => 300 * code l

def pay (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => if cl t then 14 else 7
  | some l => price t false * (300 * code l) + (300 * code l + 150)

def first (t : Date X C) : ℚ := basic F t 0 + basic F t 1 + basic F t 2 + delta t

def second (t : Date X C) : ℚ := pay F t 0 + pay F t 1 + pay F t 2 - price t false * first F t

omit [Fintype X] [Fintype C] in
theorem price_eq (t : Date X C) : (price t false : ℝ) = q t := by
  cases h : cl t <;> norm_num [price,q,h]

theorem pay_eq (t : Date X C) (h : Person) : (pay F t h : ℝ) = income F code t h := by
  unfold pay income
  cases label F t h
  · cases h : cl t <;> norm_num
  · simp [base,price_eq]

theorem first_eq (t : Date X C) : (first F t : ℝ) = W F code t := by
  have ht (h : Person) : (basic F t h : ℝ) = start F code t h := by
    unfold basic start
    cases label F t h <;> simp [base]
  have hg : (delta t : ℝ) = gap t := by
    rcases t with _|_|_ <;> norm_num [delta,gap]
  simp [first,W,ht,hg]

theorem second_eq (t : Date X C) : (second F t : ℝ) = V F code t := by
  simp [second,V,pay_eq,price_eq,first_eq]

variable (E : Type) [Fintype E]
def factor : ℚ := 100 * ((Fintype.card E : ℚ) + 3)

def stock (t : Date X C) (i : Bool) : ℚ :=
  if i then factor E * second F t + (Fintype.card E : ℚ) * (if cl t then 4 else 3)
  else factor E * first F t + (Fintype.card E : ℚ) * (if cl t then 1 else 2)

def money (h : Person ⊕ E) (t : Date X C) : ℚ :=
  match h with
  | .inl i => factor E * pay F t ((permutation F t).symm i)
  | .inr _ => if cl t then 14 else 7

theorem factor_eq : (factor E : ℝ) = scale E := by simp [factor,scale]

theorem stock_eq (t : Date X C) (i : Bool) :
    reals (stock F E) t i = scale E * (if i then V' F code E t else W' F code E t) := by
  cases i <;>
    simp only [reals,stock,V',W',Bool.false_eq_true,if_false,if_true,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_add,mul_left_comm (scale E) (Fintype.card E : ℝ),
      scalar] <;> cases h : cl t <;>
    norm_num [Labels.qty,Labels.offset,factor_eq,first_eq,second_eq]

theorem pay_main (t : Date X C) (i : Person) :
    (money F E (.inl (who F t i)) t : ℝ) = scale E * income F code t i := by
  change (money F E (.inl (permutation F t i)) t : ℝ) = _
  simp [money, factor_eq,pay_eq]

theorem pay_extra (t : Date X C) (i : E) :
    (money F E (.inr i) t : ℝ) = scale E * smallIncome E t := by
  rw [small_scaled]
  cases h : cl t <;> norm_num [money,h]

omit [Fintype X] [Fintype C] in
/-- Summing by permanent labels agrees with summing by local slots. -/
theorem sum_slots (z : Plan (Person ⊕ E) (Date X C) Bool) (t : Date X C) (i : Bool) :
    (∑ h, z h t i) = z (.inl (who F t 0)) t i + z (.inl (who F t 1)) t i +
       z (.inl (who F t 2)) t i + ∑ h : E, z (.inr h) t i := by
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp (permutation F t),Fin.sum_univ_three]
  rfl


def MonotoneSecond (U : (Person ⊕ E) → Bundle → ℝ) :=
  ∀ h, ∀ x : Bundle, (∀ g, 0 ≤ x g) → ∀ y : Bundle, (∀ g, x g ≤ y g) →
    x true < y true → U h x < U h y

def Market (U : (Person ⊕ E) → Bundle → ℝ) :=
  MonotoneSecond E U ∧ ∃ x : Plan (Person ⊕ E) (Date X C) Bool,
    Certificates.Clears (stock F E) x ∧ Budget price (some (money F E)) x ∧
    ∀ h t, ∀ z : Bundle, (∀ g, 0 ≤ z g) → cost t z ≤ (money F E h t : ℝ) →
      U h z ≤ U h (x h t)

theorem market_iff (U : (Person ⊕ E) → Bundle → ℝ) :
    Market F E U ↔ AtScale F code E (scale E) U := by
  constructor
  · rintro ⟨inc,z,⟨nn,clear⟩,hb,ho⟩
    have bill (h t) : cost t (z h t) = (money F E h t : ℝ) := (bill_eq t _).symm.trans (hb h t)
    refine ⟨inc, fun t i => z (.inl (who F t i)) t, fun t i => z (.inr i) t,
      fun t i => nn _ _,fun t i => nn _ _,?_,?_,?_,?_,?_,?_⟩
    · exact fun t i => (bill _ _).trans (pay_main F E t i)
    · exact fun t i => (bill _ _).trans (pay_extra F E t i)
    · intro t
      rw [← sum_slots,clear,stock_eq]
      rfl
    · intro t
      rw [← sum_slots,clear,stock_eq]
      rfl
    · exact fun t i y hy le => ho _ _ y hy (le.trans_eq (pay_main F E t i).symm)
    · exact fun t i y hy le => ho _ _ y hy (le.trans_eq (pay_extra F E t i).symm)
  · rintro ⟨inc,x,y,nx,ny,bx,by',cx,cy,ox,oy⟩
    let z : Plan (Person ⊕ E) (Date X C) Bool :=
      fun h t => Sum.elim (fun a => x t ((permutation F t).symm a)) (y t) h
    have zx (t i) : z (.inl (who F t i)) t = x t i := by
      change z (.inl (permutation F t i)) t = x t i
      simp [z]
    have zy (t i) : z (.inr i) t = y t i := rfl
    refine ⟨inc,z,⟨?_,?_⟩,?_,?_⟩
    · rintro (a|a) t
      · exact nx t ((permutation F t).symm a)
      · exact ny t a
    · intro t i
      rw [sum_slots F E,zx,zx,zx,stock_eq]
      cases i
      · exact cx t
      · exact cy t
    · rintro (a|a) t
      · obtain ⟨i,rfl⟩ := (assignment F t).2 a
        rw [bill_eq,zx,pay_main]
        exact bx t i
      · rw [bill_eq,zy,pay_extra]
        exact by' t a
    · rintro (a|a) t
      · obtain ⟨i,rfl⟩ := (assignment F t).2 a
        rw [zx,pay_main]
        exact ox t i
      · rw [zy,pay_extra]
        exact oy t a


theorem signed_general :
    Satisfiable F ↔ General price (stock F E) (money F E) price_pos := by
  constructor
  · intro h
    obtain ⟨U,hu,h⟩ := (integer_regular F E).mp h
    obtain ⟨_,x,hx,hb,ho⟩ := (market_iff F E U).mpr h
    refine ⟨x,hx,hb,fun h => ⟨U h,(hu h).1,(hu h).2.1,?_,?_⟩⟩
    · intro a ha h1 y hy z hz
      exact (hu h).2.2.2 hy hz ha (sub_nonneg.mpr h1) (by ring)
    · intro t y hy le
      apply ho h t y hy
      rw [← bill_eq]
      exact le.trans_eq (hb h t)
  · rintro ⟨x,hx,hb,hr⟩
    unfold Budgets.Rational at hr
    choose U _ inc _ opt using hr
    apply integer_recover F E (U := U)
    apply (market_iff F E U).mp
    refine ⟨?_,x,hx,hb,?_⟩
    · intro h y hy z le lt
      exact inc h hy (fun i => (hy i).trans (le i)) ⟨le,fun e => not_le_of_gt lt (e true)⟩
    · intro h t z hz le
      apply opt h t z hz
      rw [← bill_eq] at le
      exact le.trans_eq (hb h t).symm

omit [Fintype X] [Fintype C] in
theorem weighted (x : Date X C → Bundle) (u : Bool → ℝ → ℝ) (eu : Bool) (t : Date X C) :
    Optimal (reals price t) (reals (weights eu) t) (x t) u ↔
      ∀ y : Bundle, (∀ i, 0 ≤ y i) → cost t y ≤ cost t (x t) →
        u false (y false) + u true (y true) ≤ u false (x t false) + u true (x t true) := by
  unfold Optimal
  simp only [bill_eq]
  simp only [bool_sum]
  cases eu <;> simp only [weights,reals,Bool.false_eq_true,if_false,if_true,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> constructor <;> intro H y hy le <;>
    specialize H y hy le <;> linarith

omit [Fintype X] [Fintype C] in
theorem individual_reverse (x : Date X C → Bundle) (eu strict : Bool)
    (h : Individual price (weights eu) eu strict x) :
    ∃ u : Bool → ℝ → ℝ, (∀ g, StrictMonoOn (u g) (Set.Ici 0)) ∧ ∀ t,
      Optimal (reals price t) (reals (weights eu) t) (x t) u := by
  cases eu <;> cases strict
  · obtain ⟨u,hu,ho⟩ := h
    exact ⟨u,fun g => (hu g).2.1,ho⟩
  · obtain ⟨u,hu,ho⟩ := h
    exact ⟨u,fun g => (hu g).2.1,ho⟩
  · obtain ⟨u,hu,ho⟩ := h
    exact ⟨fun _ => u,fun _ => hu.2.1,ho⟩
  · obtain ⟨u,hu,ho⟩ := h
    exact ⟨fun _ => u,fun _ => hu.2.1,ho⟩

theorem signed_separable (eu strict : Bool) :
    Satisfiable F ↔ Separable price (stock F E) (money F E) (weights eu) eu strict := by
  constructor
  · intro h
    obtain ⟨u,hu,h⟩ := (integer_common F E).mp h
    obtain ⟨_,x,hx,hb,ho⟩ := (market_iff F E _).mpr h
    refine ⟨x,hx,hb,fun h => ?_⟩
    have hopt (t) :
        Optimal (reals price t) (reals (weights eu) t) (x h t) (fun _ => u) := by
      apply (weighted (x h) (fun _ => u) eu t).mpr
      intro y hy le
      rw [← bill_eq t (x h t),hb h t] at le
      exact ho h t y hy le
    have hu' : IncreasingConcave u := ⟨hu.1,hu.2.1,hu.2.2.concaveOn⟩
    cases eu <;> cases strict
    · exact ⟨fun _ => u,fun _ => hu',hopt⟩
    · exact ⟨fun _ => u,fun _ => hu,hopt⟩
    · exact ⟨u,hu',hopt⟩
    · exact ⟨u,hu,hopt⟩
  · rintro ⟨x,hx,hb,ho⟩
    choose u inc opt using fun h => individual_reverse (x h) eu strict (ho h)
    let U (h : Person ⊕ E) (y : Bundle) := u h false (y false) + u h true (y true)
    apply integer_recover F E (U := U)
    apply (market_iff F E U).mp
    refine ⟨?_,x,hx,hb,?_⟩
    · intro h y hy z le lt
      exact add_lt_add_of_le_of_lt
        ((inc h false).monotoneOn (hy false) ((hy false).trans (le false)) (le false))
        (inc h true (hy true) ((hy true).trans (le true)) lt)
    · intro h t y hy le
      apply (weighted (x h) (u h) eu t).mp (opt h t) y hy
      rw [← bill_eq t (x h t),hb h t]
      exact le


/-- Bound on the *values*, sufficient also for unary encoding. -/
def cap (x c k : ℕ) := 100 * (k+3) * (12 * (300 * ((x + c*3)*2)) + 500) + k*4 + 14

def Small (u : ℕ) (z : ℚ) : Prop := ∃ i : ℕ, 0 < i ∧ i ≤ u ∧ z = i

theorem Small.width {u : ℕ} {z : ℚ} (h : Small u z) : Width u z := by
  obtain ⟨i,hi,hu,rfl⟩ := h
  have ht := Nat.lt_two_pow_self (n := u)
  exact ⟨i,1,by norm_num,by simpa using hu.trans_lt ht,by simp; omega,by norm_num⟩

private theorem to_small {u : ℕ} {z : ℚ} {q : ℝ} (hb : Expanded.Bound q (z:ℝ))
    (le : q ≤ u) : Small u z := by
  obtain ⟨hz,hq,i,hi⟩ := hb
  have hp : (0 : ℝ) < i := hz.trans_eq hi.symm
  have hu : (i : ℝ) ≤ u := hi.trans_le (hq.trans le)
  have pi : 0 < i := by exact_mod_cast hp
  have ui : i ≤ u := by exact_mod_cast hu
  have eq : (i : ℚ) = z := by exact_mod_cast hi
  refine ⟨i.toNat,by omega,by omega,?_⟩
  rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg pi.le]

open Fintype

theorem sizes (X C E : Type) [Fintype X] [Fintype C] [Fintype E] :
    card (Person ⊕ E) = 3 + card E ∧
    card (Date X C) = card X + 7 * card C ∧
    (cap (card X) (card C) (card E) : ℝ) =
      scale E * limit X C + (card E : ℝ) * 4 + 14 := by
  simp [cap,scale,limit,B,Lit,ThreeAgents.Var,Date,Person,card_prod,card_sum]
  all_goals ring

theorem data (t : Date X C) (i : Bool) (h : Person ⊕ E) :
    let u := cap (card X) (card C) (card E)
    Small u (price t i) ∧ Small u (stock F E t i) ∧ Small u (money F E h t) := by
  intro u
  have eq : (u : ℝ) = _ := (sizes X C E).2.2
  obtain ⟨hq,_,hs,hw,hv⟩ := integer_data F E t 0
  have a : 0 ≤ scale E * limit X C := by unfold scale limit B; positivity
  have b : 0 ≤ (card E : ℝ) * 4 := by positivity
  refine ⟨?_,?_,?_⟩
  · have hq' : Expanded.Bound 10 (price t i : ℝ) := by
      cases i
      · rw [price_eq]
        exact hq
      · exact ⟨by norm_num [price], by norm_num [price], 1, by norm_num [price]⟩
    exact to_small hq' (by linarith)
  · have hw' : Expanded.Bound (scale E * limit X C + (card E : ℝ) * 4)
        (stock F E t i : ℝ) := by
      change Expanded.Bound _ (reals (stock F E) t i)
      rw [stock_eq]
      cases i
      · exact hw
      · exact hv
    exact to_small hw' (by linarith)
  · cases h with
    | inl i =>
      obtain ⟨j,rfl⟩ := (assignment F t).2 i
      have hh := (integer_data F E t j).2.1
      rw [← pay_main] at hh
      exact to_small hh (by linarith)
    | inr i =>
      rw [← pay_extra F E t i] at hs
      exact to_small hs (by linarith)


theorem widths (eu : Bool) :
    let d := cap (card X) (card C) (card E)
    InputWidth d (price (X := X) (C := C)) ∧ InputWidth d (stock F E) ∧
      InputWidth d (money F E) ∧ InputWidth d (weights (X := X) (C := C) eu) := by
  intro d
  refine ⟨fun t i => (data F E t i (.inl 0)).1.width,
    fun t i => (data F E t i (.inl 0)).2.1.width,
    fun h t => (data F E t false h).2.2.width,fun t i => ?_⟩
  apply Width.mono (d := 2) _ (by unfold d cap; omega)
  cases eu
  · exact Width.one (by decide)
  · exact ⟨1,2,by norm_num,by decide,by decide,by norm_num [weights]⟩

/-- Composition all the way from a signed instance to the unrestricted
certificate. Nonempty dates are needed only for finite Afriat. -/
theorem signed_general_lp [Nonempty (Date X C)] :
    Satisfiable F ↔ ∃ b, verifies (generalTable price (stock F E) (money F E)) b :=
  (signed_general F E).trans (general_iff _ _ _ price_pos)

/-- Composition for strict and weak additivity and expected utility. -/
theorem signed_separable_lp (eu strict : Bool) :
    Satisfiable F ↔ ∃ b, verifies
      (sepTable price (stock F E) (some (money F E)) (weights eu) eu strict) b :=
  (signed_separable F E eu strict).trans (separable_iff _ _ _ _ eu strict price_pos (weights_pos eu))


theorem general_lp_width (b : GeneralRows (Person ⊕ E) (Date X C) Bool → Bool) :
    let d := cap (card X) (card C) (card E)
    (compile (generalTable price (stock F E) (money F E)) b).Fits (d+d+1) := by
  intro d
  obtain ⟨p,w,m,_⟩ := widths F E true
  exact general_width (by unfold cap; omega) p w m b

theorem sep_lp_width (eu strict : Bool) (b : SepRows (Person ⊕ E) (Date X C) Bool → Bool) :
    let d := cap (card X) (card C) (card E)
    (compile (sepTable price (stock F E) (some (money F E)) (weights eu) eu strict) b).Fits
      (4*d+1) := by
  intro d
  obtain ⟨p,w,m,hπ⟩ := widths F E eu
  exact sep_width (by unfold cap; omega) p w (by rintro _ h; cases h; exact m) hπ eu strict b

def bound (x c k : ℕ) := 3 + k + (x + 7*c) + cap x c k

theorem packet_bound (X C E : Type) [Fintype X] [Fintype C] [Fintype E] :
    let s := bound (card X) (card C) (card E)
    let d := cap (card X) (card C) (card E)
    let g := card (GeneralRows (Person ⊕ E) (Date X C) Bool)
    let a := card (SepRows (Person ⊕ E) (Date X C) Bool)
    let v := card (Certificates.Var (Person ⊕ E) (Date X C) Bool)
    (g ≤ 5*s^5 ∧ packetBits g v (d+d+1) ≤ 533*s^9) ∧
    (a ≤ 5*s^5 ∧ packetBits a v (4*d+1) ≤ 533*s^9) := by
  intro s d g a v
  obtain ⟨eg,ev⟩ := general_size (Person ⊕ E) (Date X C) Bool
  obtain ⟨ea,_⟩ := sep_size (Person ⊕ E) (Date X C) Bool
  unfold g a v
  rw [eg,ev,ea,(sizes X C E).1,(sizes X C E).2.1,card_bool]
  have h : 3 + card E ≤ s := by unfold s bound; omega
  have t : card X + 7 * card C ≤ s := by unfold s bound; omega
  have i : 2 ≤ s := by omega
  have hd : d ≤ s := by unfold s bound d; omega
  exact ⟨polynomial_packet (by omega) h t i hd (by omega) (.inl rfl),
    polynomial_packet (by omega) h t i hd le_rfl (.inr rfl)⟩

/-- Conversion from the same signed input convention used for the other
dimensions. No distinctness assumptions on the literals are needed. -/
def position (i : Person) : Reductions.Pos := if i = 0 then .a else if i = 1 then .b else .c
def fromSAT (G : C → Reductions.Pos → X × Bool) : Formula X C := fun c i => G c (position i)

omit [Fintype X] [Fintype C] in
theorem convert_iff (G : C → Reductions.Pos → X × Bool) :
    Reductions.Selection.ThreeSAT G ↔ Satisfiable (fromSAT G) := by
  apply exists_congr
  intro v
  apply forall_congr'
  intro c
  constructor
  · rintro ⟨i,hi⟩
    cases i
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
    · exact ⟨2,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨position i,hi⟩

theorem sat_general (G : C → Reductions.Pos → X × Bool) (k : ℕ) :
    Reductions.Selection.ThreeSAT G ↔
      General price (stock (fromSAT G) (Fin k)) (money (fromSAT G) (Fin k)) price_pos :=
  (convert_iff G).trans (signed_general _ _)

theorem sat_separable (G : C → Reductions.Pos → X × Bool) (k : ℕ) (eu strict : Bool) :
    Reductions.Selection.ThreeSAT G ↔
      Separable price (stock (fromSAT G) (Fin k)) (money (fromSAT G) (Fin k))
        (weights eu) eu strict :=
  (convert_iff G).trans (signed_separable _ _ _ _)

end
end Equilibrium.ThreeAgents.Verifier
