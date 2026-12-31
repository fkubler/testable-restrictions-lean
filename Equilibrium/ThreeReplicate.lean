import Equilibrium.ThreeLocal

/-!
# Appendix E, extension of the unrestricted reduction to more goods

Duplicate good two at its original price. Scale the first supply and all
incomes by the number of copies. Every datum stays integral and both
directions preserve cross-expenditures up to one common positive factor.
-/
namespace Equilibrium.ThreeAgents.Verifier.Replication

noncomputable section
open Certificates Reductions Fintype
variable {H T : Type} {n : ℕ}

abbrev Goods (n : ℕ) := Option (Fin (n+1))

theorem dimension (n : ℕ) : card (Goods n) = 2+n := by
  simp only [Goods,card_option,card_fin]
  omega

def prices (n : ℕ) (p : T → Bool → ℚ) (t : T) : Goods n → ℚ
  | none => p t false
  | some _ => p t true

def supplies (n : ℕ) (w : T → Bool → ℚ) (t : T) : Goods n → ℚ
  | none => ((n:ℚ)+1) * w t false
  | some _ => w t true

def incomes (n : ℕ) (m : H → T → ℚ) (h : H) (t : T) := ((n:ℚ)+1) * m h t

theorem positive_prices (n : ℕ) {p : T → Bool → ℚ} (hp : ∀ t i, 0 < p t i) (t : T) :
    ∀ i, 0 < prices n p t i
  | none => hp t false
  | some _ => hp t true

def distribute (n : ℕ) (x : Bool → ℝ) : Goods n → ℝ
  | none => ((n:ℝ)+1) * x false
  | some _ => x true

def pool (z : Goods n → ℝ) : Bool → ℝ
  | false => z none / ((n:ℝ)+1)
  | true => (∑ j, z (some j)) / ((n:ℝ)+1)

theorem left_inverse (n : ℕ) (x : Bool → ℝ) : pool (distribute n x) = x := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  funext i
  cases i <;> simp [pool,distribute,mul_div_cancel_left₀ _ hn]

theorem cost_pool (p : T → Bool → ℚ) (t : T) (z : Goods n → ℝ) :
    (∑ i, reals (prices n p) t i * z i) =
      ((n:ℝ)+1) * ∑ i, reals p t i * pool z i := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [Fintype.sum_option, bool_sum]
  simp only [pool,prices,reals,← Finset.mul_sum]
  field_simp

variable [Fintype H] [Fintype T]

omit [Fintype T] in
theorem pooled {w : T → Bool → ℚ} {z : Plan H T (Goods n)}
    (hz : Certificates.Clears (supplies n w) z) :
    Certificates.Clears w (fun h t => pool (z h t)) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨nn,clear⟩ := hz
  constructor
  · intro h t i
    cases i
    · exact div_nonneg (nn h t none) hn.le
    · exact div_nonneg (Finset.sum_nonneg (fun _ _ => nn _ _ _)) hn.le
  · intro t i
    cases i
    · simp [pool,← Finset.sum_div,clear,reals,supplies,mul_div_cancel_left₀ _ hn.ne']
    · simp only [pool,← Finset.sum_div]
      rw [Finset.sum_comm]
      simp [clear,reals,supplies,mul_div_cancel_left₀ _ hn.ne']

omit [Fintype T] in
theorem distributed (n : ℕ) {w : T → Bool → ℚ} {x : Plan H T Bool}
    (hx : Certificates.Clears w x) :
    Certificates.Clears (supplies n w) (fun h t => distribute n (x h t)) := by
  obtain ⟨nn,clear⟩ := hx
  constructor
  · intro h t i
    cases i
    · exact mul_nonneg (by positivity) (nn h t false)
    · exact nn h t true
  · intro t i
    cases i
    · simp only [distribute,← Finset.mul_sum,clear]
      simp [reals,supplies]
    · exact clear t true


omit [Fintype H] [Fintype T] in
theorem comparisons (p : T → Bool → ℚ) (m : H → T → ℚ)
    (z : Plan H T (Goods n)) (v : Values H T) :
    (Budget (prices n p) (some (incomes n m)) z ∧
      Certificates.Ordinal (prices n p) (incomes n m) z v) ↔
      (Budget p (some m) (fun h t => pool (z h t)) ∧
      Certificates.Ordinal p m (fun h t => pool (z h t)) v) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  simp only [Budget,Certificates.Ordinal,cost_pool,incomes,Rat.cast_mul,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_one,mul_le_mul_left hn,mul_lt_mul_left hn,
    mul_right_inj' hn.ne']

omit [Fintype T] in
private theorem empty_market [IsEmpty T] {S : Type} [Fintype S] [Nonempty S]
    (p w : T → S → ℚ) (m : H → T → ℚ) (hp : ∀ t i, 0 < p t i) :
    General p w m hp := by
  let c : S → ℝ := fun _ => 1
  refine ⟨fun _ _ _ => 0,⟨fun _ _ _ => le_rfl,fun t => isEmptyElim t⟩,
    fun _ t => isEmptyElim t,fun _ => ⟨Projection.dot c,(Projection.cont _).continuousOn,
      (dot_strict (p := c) (fun _ => one_pos)).strictMonoOn _,?_,fun t => isEmptyElim t⟩⟩
  intro a _ _ x _ y _
  exact le_of_eq (by simp only [vectorBudgets,map_add,map_smul,smul_eq_mul])

theorem general_replication (n : ℕ) (p w : T → Bool → ℚ) (m : H → T → ℚ)
    (hp : ∀ t i, 0 < p t i) :
    General (prices n p) (supplies n w) (incomes n m) (positive_prices n hp) ↔
      General p w m hp := by
  rcases isEmpty_or_nonempty T with e|e
  · exact iff_of_true (empty_market _ _ _ _) (empty_market _ _ _ _)
  rw [general_iff, general_iff, point_iff, point_iff]
  simp only [general_check]
  constructor
  · rintro ⟨z,v,⟨hc,hb⟩,ho⟩
    obtain ⟨b,o⟩ := (comparisons p m z v).mp ⟨hb,ho⟩
    exact ⟨_,v,⟨pooled hc,b⟩,o⟩
  · rintro ⟨x,v,⟨hc,hb⟩,ho⟩
    let z := fun h t => distribute n (x h t)
    have hz : Budget (prices n p) (some (incomes n m)) z ∧
        Certificates.Ordinal (prices n p) (incomes n m) z v := by
      apply (comparisons p m z v).mpr
      simpa only [z,left_inverse] using And.intro hb ho
    exact ⟨z,v,⟨distributed n hc,hz.1⟩,hz.2⟩

variable {X C : Type} [Fintype X] [Fintype C]

theorem signed (G : Signed X C) (k n : ℕ) :
    Reductions.Selection.ThreeSAT G ↔
      General (prices n price) (supplies n (stock (fromSAT G) (Fin k)))
        (incomes n (money (fromSAT G) (Fin k))) (positive_prices n price_pos) :=
  (sat_general G k).trans (general_replication n _ _ _ _).symm


private theorem unchanged (n : ℕ) {u : ℕ} {z : ℚ} (h : Small u z) : Small ((n+1)*u) z := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨i,hi,hu.trans (by rw [Nat.add_mul,one_mul]; omega),eq⟩

private theorem multiplied (n : ℕ) {u : ℕ} {z : ℚ} (h : Small u z) :
    Small ((n+1)*u) (((n : ℚ)+1)*z) := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨(n+1)*i,by positivity,Nat.mul_le_mul_left _ hu,by simp [eq]⟩

theorem data (G : Signed X C) (k n : ℕ) (t : Date X C) (i : Goods n) (h : Person ⊕ Fin k) :
    let d := (n+1) * cap (card X) (card C) k
    Small d (prices n price t i) ∧ Small d (supplies n (stock (fromSAT G) (Fin k)) t i) ∧
      Small d (incomes n (money (fromSAT G) (Fin k)) h t) := by
  intro d
  have a := Verifier.data (fromSAT G) (Fin k) t false h
  have b := Verifier.data (fromSAT G) (Fin k) t true h
  simp only [card_fin] at a b
  cases i
  · exact ⟨unchanged n a.1,multiplied n a.2.1,multiplied n a.2.2⟩
  · exact ⟨unchanged n b.1,unchanged n b.2.1,multiplied n b.2.2⟩

def row (k n : ℕ) (G : Signed X C) (t : Date X C) :=
  (prices n price t, supplies n (stock (fromSAT G) (Fin k)) t,
    fun h => incomes n (money (fromSAT G) (Fin k)) h t)

theorem local_data (k n : ℕ) (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    row k n G t = row k n G' t := by
  have e := Verifier.local_data (Fin k) false t G G' h
  simp only [dateData,Prod.mk.injEq,true_and,and_true] at e
  have q := e.1
  have r := congrFun e.2
  unfold row
  refine congrArg (Prod.mk _) (Prod.ext ?_ ?_)
  · funext i
    cases i <;> simp only [supplies,q]
  · funext a
    exact congrArg (((n:ℚ)+1) * ·) (r a)

theorem widths (G : Signed X C) (k n : ℕ) :
    let d := (n+1) * cap (card X) (card C) k
    InputWidth d (prices n (price (X:=X) (C:=C))) ∧
      InputWidth d (supplies n (stock (fromSAT G) (Fin k))) ∧
      InputWidth d (incomes n (money (fromSAT G) (Fin k))) :=
  ⟨fun t i => (data G k n t i (.inl 0)).1.width,
   fun t i => (data G k n t i (.inl 0)).2.1.width,
   fun h t => (data G k n t none h).2.2.width⟩

theorem lp_width (G : Signed X C) (k n : ℕ)
    (b : GeneralRows (Person ⊕ Fin k) (Date X C) (Goods n) → Bool) :
    let d := (n+1) * cap (card X) (card C) k
    (compile (generalTable (prices n price) (supplies n (stock (fromSAT G) (Fin k)))
      (incomes n (money (fromSAT G) (Fin k)))) b).Fits (d+d+1) := by
  intro d
  obtain ⟨p,w,m⟩ := widths G k n
  exact general_width (by unfold cap; apply Nat.succ_le_of_lt; positivity) p w m b


theorem signed_lp [Nonempty (Date X C)] (G : Signed X C) (k n : ℕ) :
    Reductions.Selection.ThreeSAT G ↔
      ∃ b, verifies (generalTable (prices n price) (supplies n (stock (fromSAT G) (Fin k)))
        (incomes n (money (fromSAT G) (Fin k)))) b :=
  (signed G k n).trans (general_iff _ _ _ _)

def bound (x c k n : ℕ) := 3 + k + (x + 7*c) + (2+n) + (n+1)*cap x c k

theorem packet_bound (X C : Type) [Fintype X] [Fintype C] (k n : ℕ) :
    let s := bound (card X) (card C) k n
    let d := (n+1)*cap (card X) (card C) k
    let g := card (GeneralRows (Person ⊕ Fin k) (Date X C) (Goods n))
    let v := card (Certificates.Var (Person ⊕ Fin k) (Date X C) (Goods n))
    g ≤ 5*s^5 ∧ packetBits g v (d+d+1) ≤ 533*s^9 := by
  intro s d g v
  obtain ⟨eg,ev⟩ := general_size (Person ⊕ Fin k) (Date X C) (Goods n)
  unfold g v
  rw [eg,ev,(sizes X C (Fin k)).1,(sizes X C (Fin k)).2.1,card_fin,dimension]
  have h : 3 + k ≤ s := by unfold s bound; omega
  have t : card X + 7 * card C ≤ s := by unfold s bound; omega
  have i : 2 + n ≤ s := by unfold s bound; omega
  have hd : d ≤ s := by unfold s bound d; omega
  exact polynomial_packet (by omega) h t i hd (by omega) (.inl rfl)

end
end Equilibrium.ThreeAgents.Verifier.Replication

