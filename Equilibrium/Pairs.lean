import Equilibrium.Base

/-! Appendix P. Orient a shortest violation so that its last arrow is marked.
The two endpoint prices then separate the interior prices in incompatible ways.
This avoids assuming distinct prices or distinct bundles. -/

namespace Equilibrium
variable {T : Type*}

def Path (R : T → T → Prop) (s : ℕ → T) (n : ℕ) : Prop :=
  ∀ i, i < n → R (s i) (s (i+1))

/-- The diagonal of the cross-expenditure matrix contains own expenditures. -/
def GARP (c : T → T → ℝ) : Prop :=
  ∀ (s : ℕ → T) (n : ℕ), Path (fun i j => c i j ≤ c i i) s n →
    c (s n) (s n) ≤ c (s n) (s 0)

def PairwiseGARP (c : T → T → ℝ) : Prop :=
  ∀ i j, c i j ≤ c i i → c j j ≤ c j i

theorem GARP.pairs {c : T → T → ℝ} (h : GARP c) : PairwiseGARP c := by
  intro i j hij
  apply h (fun k => if k = 0 then i else j) 1
  intro k hk
  obtain rfl : k = 0 := by omega
  exact hij

namespace Pairs
private def Between (a b z : ℝ) := (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)

private theorem affine {a b z u v : ℝ} (h : Between a b z) :
    a * u + v ≤ z * u + v ∨ b * u + v ≤ z * u + v := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases le_total 0 u with hu | hu
  · exact Or.inl (add_le_add_right (mul_le_mul_of_nonneg_right h₁ hu) _)
  · exact Or.inr (add_le_add_right (mul_le_mul_of_nonpos_right h₂ hu) _)
  · exact Or.inr (add_le_add_right (mul_le_mul_of_nonneg_right h₁ hu) _)
  · exact Or.inl (add_le_add_right (mul_le_mul_of_nonpos_right h₂ hu) _)

private theorem joins {a b c z : ℝ} (h : ¬ Between a b z) (g : ¬ Between b c z) :
    ¬ Between a c z := by
  rcases le_total z b with e|e <;> rintro (⟨u,v⟩ | ⟨u,v⟩)
  · exact h (.inl ⟨u,e⟩)
  · exact g (.inr ⟨u,e⟩)
  · exact g (.inl ⟨e,v⟩)
  · exact h (.inr ⟨e,v⟩)

/-- The price geometry of a shortest violating walk with a marked closing edge. -/
private theorem impossible (q x y : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (rep : ∀ i j, c i j = q i * x j + y j)
    (n : ℕ) (hn : 2 ≤ n)
    (step : ∀ i, i < n → c i (i+1) ≤ c i i)
    (close : c n 0 ≤ c n n)
    (d₀ : c n 0 < c n 1) (alt : c n 0 < c n n ∨ c 1 1 < c 1 0)
    (back : ∀ i j, i ≤ j → j ≤ n → j - i < n → c j j ≤ c j i)
    (skip : ∀ i j, i + 1 < j → j ≤ n → c i i < c i j) : False := by
  have hn' : ¬ Between (q 0) (q 1) (q n) := by
    intro h
    have a := step 0 (by omega)
    have b := back 0 1 (by omega) (by omega) (by omega)
    have d := d₀
    simp only [rep] at a b d
    rcases affine (u := x 0 - x 1) (v := y 0 - y 1) h with hp|hp <;> linarith
  have leftEnd (i : ℕ) (hi : 0 < i) (hin : i < n) :
      ¬ Between (q i) (q (i+1)) (q 0) := by
    intro h
    have a := (step i hin).trans (back 1 i hi hin.le (by omega))
    have b := back 1 (i+1) (by omega) (by omega) (by omega)
    have d := (step 0 (by omega)).trans_lt (skip 0 (i+1) (by omega) (by omega))
    simp only [rep] at a b d
    rcases affine (u := x 1 - x (i+1)) (v := y 1 - y (i+1)) h with hp|hp <;> linarith
  have outside (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ n) :
      ¬ Between (q 1) (q k) (q 0) := by
    induction k, hk using Nat.le_induction with
    | base => exact leftEnd 1 (by omega) (by omega)
    | succ k hk ih => exact joins (ih (by omega)) (leftEnd k (by omega) hle)
  have hmid : Between (q 0) (q n) (q 1) := by
    have h₀ := outside n hn le_rfl
    rcases le_total (q 0) (q n) with ht|ht
    · left; constructor
      · exact le_of_not_gt (fun hl => h₀ (.inl ⟨hl.le, ht⟩))
      · exact le_of_not_gt (fun hl => hn' (.inl ⟨ht,hl.le⟩))
    · right; constructor
      · exact le_of_not_gt (fun hl => hn' (.inr ⟨hl.le,ht⟩))
      · exact le_of_not_gt (fun hl => h₀ (.inr ⟨ht,hl.le⟩))
  have a := skip 0 2 (by omega) hn
  have b := back 2 n hn le_rfl (by omega)
  have d := (step 1 (by omega)).trans (back 0 1 (by omega) (by omega) (by omega))
  simp only [rep] at a b d close alt
  have t := step 1 (by omega)
  simp only [rep] at t
  rcases alt with al|al <;>
   rcases affine (u := x 2 - x 0) (v := y 2 - y 0) hmid with hp|hp <;> linarith


/-- Lemma 2, GARP. Coefficients and bundles need not be positive. -/
theorem garp_iff_pairwise {c : T → T → ℝ} (q x y : T → ℝ)
    (rep : ∀ i j, c i j = q i * x j + y j) :
    GARP c ↔ PairwiseGARP c := by
  classical
  refine ⟨GARP.pairs, ?_⟩
  intro hp
  let Bad := fun n : ℕ => ∃ s : ℕ → T,
    Path (fun i j => c i j ≤ c i i) s n ∧ c (s n) (s 0) < c (s n) (s n)
  by_contra hb
  have ex : ∃ n, Bad n := by
    unfold GARP at hb
    push_neg at hb
    obtain ⟨s,n,h,k⟩ := hb
    exact ⟨n,s,h,k⟩
  let n := Nat.find ex
  obtain ⟨s,hs,hc⟩ := Nat.find_spec ex
  change Path _ s n at hs
  change c (s n) (s 0) < c (s n) (s n) at hc
  have minimal {r : ℕ} (h : Bad r) : n ≤ r := Nat.find_min' ex h
  have hn : 2 ≤ n := by
    by_contra h
    rcases (show n = 0 ∨ n = 1 by omega) with hz | hz
    · rw [hz] at hc
      exact lt_irrefl _ hc
    · rw [hz] at hs hc
      exact not_lt_of_ge (hp _ _ (hs 0 (by decide))) hc
  refine impossible (q ∘ s) (x ∘ s) (y ∘ s) (fun i j => c (s i) (s j))
    (fun i j => rep _ _) n hn hs hc.le ?_ (Or.inl hc) ?_ ?_
  · apply hc.trans_le
    apply le_of_not_gt
    intro h
    apply not_le_of_gt (show n-1 < n by omega)
    apply minimal
    refine ⟨fun k => s (1+k), fun k hk => hs (1+k) (by omega), ?_⟩
    dsimp only; rw [show 1+(n-1) = n by omega]; exact h
  · intro i j hij hj hlen
    dsimp only
    by_contra! h
    apply not_le_of_gt hlen
    apply minimal
    refine ⟨fun k => s (i+k), fun k hk => hs (i+k) (by omega), ?_⟩
    dsimp only; rw [Nat.add_sub_of_le hij, Nat.add_zero]; exact h
  · intro i j hij hj
    dsimp only
    apply lt_of_not_ge; intro hback
    let r := n - j + i + 1
    let v := fun k : ℕ => if k ≤ i then s k else s (k + j - (i+1))
    have end_eq : v r = s n := by
      unfold v r
      rw [if_neg (by omega)]
      congr 1
      omega
    have shorter : Bad r := by
      refine ⟨v, ?_, ?_⟩
      · intro k hk
        unfold v
        unfold r at hk
        rcases lt_trichotomy k i with u|u|u
        · rw [if_pos u.le, if_pos (by omega)]
          exact hs k (by omega)
        · subst k
          rw [if_pos le_rfl, if_neg (by omega), show i + 1 + j - (i+1) = j by omega]
          exact hback
        · rw [if_neg (by omega), if_neg (by omega),
              show k+1+j-(i+1) = k+j-(i+1)+1 by omega]
          exact hs _ (by omega)
      · rw [end_eq, show v 0 = s 0 from if_pos (Nat.zero_le _)]
        exact hc
    have := minimal shorter
    unfold r at this
    omega


/-- SARP requires that the endpoints of any closed affordable walk coincide
as bundles. It allows repetitions of a bundle at different prices. -/
def SARP (c : T → T → ℝ) (x y : T → ℝ) : Prop :=
  ∀ s n, Path (fun i j => c i j ≤ c i i) s n → c (s n) (s 0) ≤ c (s n) (s n) →
    (x (s n),y (s n)) = (x (s 0),y (s 0))

def PairwiseSARP (c : T → T → ℝ) (x y : T → ℝ) : Prop :=
  ∀ i j, c i j ≤ c i i → c j i ≤ c j j → (x j,y j) = (x i,y i)

/-- Lemma 2, SARP. -/
theorem sarp_iff_pairwise {c : T → T → ℝ} (q x y : T → ℝ)
    (rep : ∀ i j, c i j = q i * x j + y j) :
    SARP c x y ↔ PairwiseSARP c x y := by
  classical
  constructor
  · intro h i j hij hji
    apply h (fun k => if k = 0 then i else j) 1 _ hji
    intro k hk
    obtain rfl : k = 0 := by omega
    exact hij
  intro hp
  let Bad := fun n : ℕ => ∃ s : ℕ → T,
    Path (fun i j => c i j ≤ c i i) s n ∧ c (s n) (s 0) ≤ c (s n) (s n) ∧
      (x (s n),y (s n)) ≠ (x (s 0),y (s 0))
  by_contra hb
  have ex : ∃ n, Bad n := by
    unfold SARP at hb
    push_neg at hb
    obtain ⟨s,n,h,k,ne⟩ := hb
    exact ⟨n,s,h,k,ne⟩
  let n := Nat.find ex
  obtain ⟨s,hs,hc⟩ := Nat.find_spec ex
  change Path _ s n at hs
  change c (s n) (s 0) ≤ c (s n) (s n) ∧
    (x (s n),y (s n)) ≠ (x (s 0),y (s 0)) at hc
  have minimal {r : ℕ} (h : Bad r) : n ≤ r := Nat.find_min' ex h
  have hn : 2 ≤ n := by
    by_contra h
    rcases (show n = 0 ∨ n = 1 by omega) with hz | hz
    · rw [hz] at hc
      exact hc.2 rfl
    · rw [hz] at hs hc
      exact hc.2 (hp _ _ (hs 0 (by decide)) hc.1)
  have short (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) (hlen : j-i < n)
      (h : c (s j) (s i) ≤ c (s j) (s j)) :
      (x (s j), y (s j)) = (x (s i), y (s i)) := by
    by_contra he
    apply not_le_of_gt hlen
    apply minimal
    refine ⟨fun k => s (i+k), fun k hk => hs (i+k) (by omega), ?_⟩
    dsimp only; rw [Nat.add_sub_of_le hij, Nat.add_zero]; exact ⟨h,he⟩
  have skip : ∀ i j, i + 1 < j → j ≤ n → c (s i) (s i) < c (s i) (s j) := by
    intro i j hij hj
    apply lt_of_not_ge; intro hback
    let r := n - j + i + 1
    let v := fun k : ℕ => if k ≤ i then s k else s (k + j - (i+1))
    have end_eq : v r = s n := by
      unfold v r
      rw [if_neg (by omega)]
      congr 1
      omega
    have shorter : Bad r := by
      refine ⟨v, ?_, ?_⟩
      · intro k hk
        unfold v
        unfold r at hk
        rcases lt_trichotomy k i with u|u|u
        · rw [if_pos u.le, if_pos (by omega)]
          exact hs k (by omega)
        · subst k
          rw [if_pos le_rfl, if_neg (by omega), show i + 1 + j - (i+1) = j by omega]
          exact hback
        · rw [if_neg (by omega), if_neg (by omega),
              show k+1+j-(i+1) = k+j-(i+1)+1 by omega]
          exact hs _ (by omega)
      · rw [end_eq, show v 0 = s 0 from if_pos (Nat.zero_le _)]
        exact hc
    have := minimal shorter
    unfold r at this
    omega


  have first : c (s n) (s 0) < c (s n) (s 1) := by
    apply hc.1.trans_lt
    apply lt_of_not_ge
    intro h
    obtain ⟨e,f⟩ := Prod.mk.inj (short 1 n (by omega) le_rfl (by omega) h)
    have h' := skip 0 n (by omega) le_rfl
    have h₀ := hs 0 (by omega)
    simp only [rep,e,f] at h' h₀
    exact not_lt_of_ge h₀ h'
  refine impossible (q ∘ s) (x ∘ s) (y ∘ s) (fun i j => c (s i) (s j))
    (fun i j => rep _ _) n hn hs hc.1 first (Or.inr ?_) ?_ skip
  · apply lt_of_not_ge
    intro h
    obtain ⟨e,f⟩ := Prod.mk.inj (short 0 1 (by omega) (by omega) (by omega) h)
    simp [rep,e,f] at first
  · intro i j hij hj hlen
    apply le_of_not_gt
    intro h
    obtain ⟨e,f⟩ := Prod.mk.inj (short i j hij hj hlen h.le)
    simp [rep,e,f] at h

end Pairs
end Equilibrium
