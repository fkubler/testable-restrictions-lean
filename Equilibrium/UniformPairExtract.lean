import Equilibrium.UniformPair

/-!
# Theorem 4, extraction at the relative prices one and two

The ordinal witness from the LP supplies both weak and strict revealed
preference comparisons. After removing the additional consumers, whose
combined demand is small, the original three slots still force a
consistent choice of a true literal in each clause.
-/
namespace Equilibrium.ThreeAgents.UniformPair
noncomputable section
open Expanded Certificates
open scoped Classical

variable {X C : Type} (F : Formula X C)

private def expense (t : Date X C) (x : Bundle) := (price t false : ℝ) * x false + x true

variable [Fintype X] [Fintype C] [Numbering X C]
variable (E : Type) [Fintype E] (z : Plan (Person ⊕ E) (Date X C) Bool)

/-- Divide the three consumers' bundles by the common scale and put them
back in the local slots. -/
private def slot (t : Date X C) (h : Person) (g : Bool) :=
  z (.inl (who F t h)) t g / scale E

omit [Fintype X] [Fintype C] [Numbering X C] in
private theorem slot_bill (t r : Date X C) (j : Person) :
    (∑ i, reals price t i * z (.inl (who F r j)) r i) =
      scale E * expense t (slot F E z r j) := by
  rw [bill]
  unfold slot expense
  have hn := (scale_pos E).ne'
  field_simp


private theorem slot_budget (hb : Budget price (some (money F E)) z)
    (t : Date X C) (i : Person) :
    expense t (slot F E z t i) = (pay F t i : ℝ) := by
  apply mul_left_cancel₀ (scale_pos E).ne'
  rw [← slot_bill, hb _ t, pay_main]

private def Comparisons (x : Date X C → Person → Bundle) (y : Date X C → Person → ℝ) :=
  ∀ t i r j, who F t i = who F r j →
    (expense t (x r j) ≤ (pay F t i : ℝ) → y r j ≤ y t i) ∧
    (expense t (x r j) < (pay F t i : ℝ) → y r j < y t i)

private theorem slot_comparisons (v : Values (Person ⊕ E) (Date X C))
    (ord : Certificates.Ordinal price (money F E) z v) :
    Comparisons F (slot F E z) (fun t i => v (.inl (who F t i)) t) := by
  intro t i r j e
  have h := ord (.inl (who F t i)) t r
  rw [pay_main,e,slot_bill] at h
  simp only [e]
  exact ⟨fun le => h.1 (mul_le_mul_of_nonneg_left le (scale_pos E).le),
    fun lt => h.2 (mul_lt_mul_of_pos_left lt (scale_pos E))⟩

private theorem extras (nn : ∀ h t i, 0 ≤ z h t i)
    (hb : Budget price (some (money F E)) z) (t : Date X C) :
    0 ≤ (∑ e : E, z (.inr e) t false) ∧
    (∑ e : E, z (.inr e) t false) ≤ (Fintype.card E : ℝ) * 3 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => nn _ _ _),?_⟩
  have bound (e : E) : z (.inr e) t false ≤ 3 := by
    have h := hb (.inr e) t
    rw [bill] at h
    cases hc : cl t <;> norm_num [money,price,hc] at h <;>
      linarith only [h,nn (.inr e) t true,nn (.inr e) t false]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun e _ => bound e)

private theorem approx_clear (hc : Certificates.Clears (stock F E) z)
    (hb : Budget price (some (money F E)) z) (t : Date X C) :
    let x := slot F E z t
    W F code t - 1/10 ≤ x 0 false + x 1 false + x 2 false ∧
      x 0 false + x 1 false + x 2 false ≤ W F code t + 1/10 := by
  obtain ⟨a,b⟩ := extras F E z hc.1 hb t
  have sum := hc.2 t false
  rw [Verifier.sum_slots F E] at sum
  simp only [slot,← add_div,le_div_iff₀ (scale_pos E),div_le_iff₀ (scale_pos E)]
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card E)
  cases eq : cl t <;>
    norm_num [reals,stock,eq,Verifier.factor_eq,first_eq] at sum <;>
    unfold scale at sum ⊢ <;> constructor <;> linarith only [sum,a,b,hn]

private theorem active_pay {t : Date X C} {i : Person} {l : Lit X C}
    (lab : label F t i = some l) :
    (pay F t i : ℝ) = (price t false : ℝ) * base code l + (base code l + 150) := by
  simp [pay,lab,base]

/-- At price two a strict excess over the reference quantity propagates
to the same person's observation at price one. Otherwise, each of the
two bundles is affordable on the other budget and one is strictly so. -/
private theorem propagate {x : Date X C → Person → Bundle} {y : Date X C → Person → ℝ}
    (budget : ∀ t i, expense t (x t i) = (pay F t i : ℝ)) (ord : Comparisons F x y)
    (l : Lit X C) (t : Date X C) (i : Person) (hc : cl t = true)
    (lab : label F t i = some l) (wh : who F t i = owner F l)
    (hi : base code l < x t i false) :
    base code l < x (.inl l.1) (vi l.2) false := by
  let r : Date X C := .inl l.1
  let j := vi l.2
  have lab' : label F r j = some l := by
    rcases l with ⟨v,b⟩; cases b <;> rfl
  have wh' : who F r j = owner F l := by
    rcases l with ⟨v,b⟩; cases b <;> rfl
  have same := wh.trans wh'.symm
  have ht : (price t false : ℝ) = 2 := by norm_num [price,hc]
  have hr : (price r false : ℝ) = 1 := by norm_num [price,r,cl]
  have eq := budget t i
  have eq' := budget r j
  rw [expense,active_pay F lab,ht] at eq
  rw [expense,active_pay F lab',hr] at eq'
  apply lt_of_not_ge
  intro low
  change x r j false ≤ base code l at low
  have weak : y r j ≤ y t i := (ord t i r j same).1 (by
    rw [expense,active_pay F lab,ht]; linarith only [low,eq'])
  have strict : y t i < y r j := (ord r j t i same.symm).2 (by
    rw [expense,active_pay F lab',hr]; linarith only [hi,eq])
  exact not_lt_of_ge weak strict

private theorem extract_slots {x : Date X C → Person → Bundle} {y : Date X C → Person → ℝ}
    (nonneg : ∀ t h g, 0 ≤ x t h g)
    (budget : ∀ t i, expense t (x t i) = (pay F t i : ℝ))
    (clear : ∀ t, W F code t - 1/10 ≤ x t 0 false + x t 1 false + x t 2 false ∧
      x t 0 false + x t 1 false + x t 2 false ≤ W F code t + 1/10)
    (ord : Comparisons F x y) : Satisfiable F := by
  let selected (l : Lit X C) := base code l < x (.inl l.1) (vi l.2) false
  have no (u : Var X C) : ¬ (selected (u,true) ∧ selected (u,false)) := by
    rintro ⟨a,b⟩
    have e := (clear (.inl u)).2
    simp [W,start,label,gap] at e
    change base code (u,true) < x (.inl u) 0 false at a
    change base code (u,false) < x (.inl u) 1 false at b
    linarith only [e,a,b,nonneg (.inl u) 2 false]
  have force := propagate F budget ord
  let v : X → Bool := fun a => decide (selected (.inl a,true))
  refine ⟨v,fun i => ?_⟩
  have pos : ∃ j : Person, base (code (X := X)) (.inr (i,j),true) < x (.inr (.inl i)) j false := by
    apply Classical.byContradiction
    intro hh
    push_neg at hh
    have e := (clear (.inr (.inl i))).1
    simp [W,start,label,gap] at e
    linarith only [e,hh 0,hh 1,hh 2]
  obtain ⟨j,hj⟩ := pos
  have yes := force (.inr (i,j),true) (.inr (.inl i)) j rfl rfl
    (by fin_cases j <;> rfl) hj
  let t : Date X C := .inr (.inr (i,j))
  have small : x t 1 false ≤ base (code (X := X)) (.inr (i,j),false) :=
    le_of_not_gt (fun h => no _ ⟨yes,force _ t 1 rfl rfl rfl h⟩)
  have ex : 2 * x t 2 false + x t 2 true = 3 := by
    simpa [expense,price,pay,t,cl,label] using budget t 2
  have hi : base code (old F i j) < x t 0 false := by
    have e := (clear t).1
    change base code (old F i j) + base (code (X := X)) (.inr (i,j),false) + 0 + 2 - 1/10 ≤ _ at e
    linarith only [small,ex,e,nonneg t 2 true]
  have hv := force (old F i j) t 0 rfl rfl rfl hi
  refine ⟨j,?_⟩
  change selected (old F i j) at hv
  unfold old at hv
  cases he : (F i j).2
  · rw [he] at hv
    have hn : ¬ selected (.inl (F i j).1,true) := fun h => no _ ⟨h,hv⟩
    simp [v,hn]
  · rw [he] at hv
    simp [v,hv]

/-- Reverse implication of Theorem 4 for exactly the relative prices
one and two, with any finite number of additional consumers. -/
theorem recover [Nonempty (Date X C)] :
    General price (stock F E) (money F E) price_pos → Satisfiable F := by
  rw [general_iff,point_iff]
  rintro ⟨z,v,h⟩
  obtain ⟨⟨hc,hb⟩,ord⟩ := (general_check _ _ _ z v).mp h
  exact extract_slots F (fun _ _ _ => div_nonneg (hc.1 _ _ _) (scale_pos E).le)
    (slot_budget F E z hb) (approx_clear F E z hc hb) (slot_comparisons F E z v ord)

end
end Equilibrium.ThreeAgents.UniformPair
