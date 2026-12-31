import Equilibrium.HiddenIncome

/-!
# Appendix N.3, binary lengths for all dimensions

All prices in the final economy are divided by the number of states.
We bound both integers of a positive fraction for each price, supply,
and uniform probability. Fractions need not be reduced. At fixed k and n,
the bit bound per integer is linear in variables plus clauses.
-/

namespace Equilibrium.Reductions.N.Large
noncomputable section
open Reduction CommonBeliefs

/-- Each of the two unsigned binary fields fits in b bits. -/
def Bits (b : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p < 2^b ∧ q < 2^b ∧ x = (p : ℝ) / q

namespace Bits
variable {b c : ℕ} {x y : ℝ}

theorem mono (hx : Bits b x) (h : b ≤ c) : Bits c x := by
  obtain ⟨p,q,hp,hq,l,r,e⟩ := hx
  have up : (2:ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) h
  exact ⟨p,q,hp,hq,l.trans_le up,r.trans_le up,e⟩

theorem ofNat {i : ℕ} (h : 0 < i) (hi : i < 2^b) : Bits b i :=
  ⟨i,1,h,by decide,hi,lt_of_le_of_lt h hi,by simp⟩

theorem nat {i : ℕ} (h : 0 < i) : Bits i i := ofNat h (Nat.lt_two_pow_self)

theorem one : Bits 1 1 := ⟨1,1,by decide,by decide,by decide,by decide,by norm_num⟩

private theorem product {p q : ℕ} (l : p < 2^b) (r : q < 2^c) : p*q < 2^(b+c) := by
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ l.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left r (by positivity))

theorem mul (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x*y) := by
  obtain ⟨p,q,hp,hq,l,r,rfl⟩ := hx
  obtain ⟨s,t,hs,ht,u,v,rfl⟩ := hy
  refine ⟨p*s,q*t,by positivity,by positivity,product l u,product r v,?_⟩
  push_cast
  exact div_mul_div_comm _ _ _ _

theorem div (hx : Bits b x) (hy : Bits c y) : Bits (b+c) (x/y) := by
  obtain ⟨p,q,hp,hq,l,r,rfl⟩ := hx
  obtain ⟨s,t,hs,ht,u,v,rfl⟩ := hy
  refine ⟨p*t,q*s,by positivity,by positivity,product l v,product r u,?_⟩
  push_cast
  rw [div_eq_mul_inv _ (_/_), inv_div, div_mul_div_comm]

theorem add (hx : Bits b x) (hy : Bits c y) : Bits (b+c+1) (x+y) := by
  obtain ⟨p,q,hp,hq,l,r,rfl⟩ := hx
  obtain ⟨s,t,hs,ht,u,v,rfl⟩ := hy
  have pl := product l v
  have pr := product r u
  have den := product r v
  refine ⟨p*t+q*s,q*t,by positivity,by positivity,?_,?_,?_⟩
  · rw [pow_succ]; omega
  · rw [pow_succ]; omega
  · push_cast
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have ht' : (t : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem power (i : ℕ) : Bits (8*i+1) ((200:ℝ)^i) := by
  have bound : 200^i < (2:ℕ)^(8*i+1) := by
    rw [pow_succ,pow_mul]
    have a : (200:ℕ)^i ≤ (2^8)^i := Nat.pow_le_pow_left (by decide) i
    have z : 0 < (200:ℕ)^i := by positivity
    omega
  have h := ofNat (by positivity) bound
  push_cast at h
  exact h

end Bits

/-- Bounds for k extra consumers and n extra states. -/
def digits (v c k n : ℕ) := 96*(v+c) + 10*n + (k+8)*(k+1) + k + 48

private theorem tier_size (k j : ℕ) :
    Bits ((k+8)*(j+1)) (CommonBeliefs.tier k j) := by
  have count : Bits (k+2) (Fintype.card (Bool ⊕ Fin k) : ℝ) := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Nat.add_comm 2 k]
    exact Bits.nat (by omega)
  induction j with
  | zero =>
    rw [CommonBeliefs.tier]
    have h : Bits 4 14 := ⟨14,1,by decide,by decide,by decide,by decide,by norm_num⟩
    exact ((count.mul h).add Bits.one).mono (by omega)
  | succ j ih =>
    rw [CommonBeliefs.tier]
    apply ((count.mul (ih.add Bits.one)).add Bits.one).mono
    rw [Nat.mul_succ (k+8) (j+1)]
    omega

private theorem state_size (n : ℕ) :
    Bits (n+3) (Fintype.card (States n) : ℝ) := by
  rw [(dimensions 0 n).2, Nat.add_comm]
  exact Bits.nat (by omega)

private theorem tail_size (n : ℕ) (i : States n) :
    Bits (n+9) (6 + ((Fintype.equivFin (States n) i).val : ℝ)) := by
  let j := (Fintype.equivFin (States n) i).val
  have h : j < 3+n := (Fintype.equivFin (States n) i).isLt.trans_eq (dimensions 0 n).2
  have e : Bits (n+9) ((6+j:ℕ) : ℝ) := (Bits.nat (by omega : 0 < 6+j)).mono (by omega)
  push_cast at e
  exact e

variable {X C : Type} [Fintype X] [Fintype C]

theorem date_count (k : ℕ) :
    Fintype.card (Node X C ⊕ Fin k) ≤ Fintype.card X + 6*Fintype.card C + k := by
  rw [Fintype.card_sum,Fintype.card_fin]
  have h := dates_size (X := X) (C := C)
  simp only [Fintype.card_sum,Fintype.card_prod,pos_card,Fintype.card_bool] at h
  omega

private theorem group_count :
    Fintype.card (Group X C) ≤ 3*(Fintype.card X + Fintype.card C) := by
  have h := groups_size (X := X) (C := C)
  simp only [Fintype.card_sum,Fintype.card_prod,pos_card] at h
  omega

private theorem level_size :
    Bits (96*(Fintype.card X + Fintype.card C)+9) (level X C) := by
  unfold level
  apply (Bits.power _).mono
  have h := group_count (X := X) (C := C)
  omega

private theorem scale_size (g : Group X C) :
    Bits (96*(Fintype.card X + Fintype.card C)+1) (scale number g) := by
  have ht : tier g < 4 := by cases g <;> norm_num [tier]
  have he := Nat.mul_le_mul_right (Fintype.card (Group X C)) ht
  rw [Nat.succ_mul] at he
  have hi := (Fintype.equivFin _ g).isLt
  have h := group_count (X := X) (C := C)
  unfold scale
  apply (Bits.power _).mono
  unfold number
  omega

private theorem eps_size (k : ℕ) :
    Bits (96*(Fintype.card X + Fintype.card C)+k+11) (epsilon X C k) := by
  have count : Bits (k+1) ((k:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Bits.nat (by omega : 0 < k+1)
  exact (Bits.one.div (count.mul (level_size (X := X) (C := C)))).mono (by omega)

private theorem premium_size (i : Pos) : Bits 7 (premium i) := by
  unfold premium
  split
  · exact ⟨101,100,by decide,by decide,by decide,by decide,by norm_num⟩
  · exact Bits.one.mono (by decide)

private theorem main_size (F : C → Pos → X) (n : ℕ)
    (t : Node X C) (i : States n) :
    let b := 96*(Fintype.card X+Fintype.card C) + 8*n + 18
    Bits b (mainP F n t i) ∧ Bits b (mainW F n t i) := by
  have four : Bits 3 4 := ⟨4,1,by decide,by decide,by decide,by decide,by norm_num⟩
  dsimp only
  cases i with
  | inl i =>
    have supply_size : Bits 4 (if i = Pos.a then (13:ℝ) else 4) := by
      split
      · exact ⟨13,1,by decide,by decide,by decide,by decide,by norm_num⟩
      · exact four.mono (by decide)
    have h := scale_size (group F t i)
    exact ⟨((premium_size i).mul h).mono (by omega), (supply_size.div h).mono (by omega)⟩
  | inr j =>
    have h := (level_size (X := X) (C := C)).mul (Bits.power j.val)
    exact ⟨h.mono (by omega), (four.div h).mono (by omega)⟩


private theorem extra_price_size (n k : ℕ) (j : Fin k) (i : States n) :
    Bits (n+9) (extraP (a n) (b n) (c n) k j i) := by
  unfold extraP
  split_ifs
  · have h : Bits 3 5 := ⟨5,1,by decide,by decide,by decide,by decide,by norm_num⟩
    exact h.mono (by omega)
  · have h : Bits 3 4 := ⟨4,1,by decide,by decide,by decide,by decide,by norm_num⟩
    exact h.mono (by omega)
  · exact Bits.one.mono (by omega)
  · exact tail_size n i

private theorem extra_supply_size (n k : ℕ) (j : Fin k) (i : States n) :
    Bits (digits (Fintype.card X) (Fintype.card C) k n)
      (extraW (a n) (b n) (c n) k (epsilon X C k) j i) := by
  have he := eps_size (X := X) (C := C) k
  have bound : (k+8)*(j.val+1) ≤ (k+8)*(k+1) := Nat.mul_le_mul_left (k+8) (Nat.succ_le_succ j.isLt.le)
  have ht := tier_size k j.val
  unfold extraW digits
  split_ifs
  · exact he.mono (by omega)
  · exact ht.mono (by omega)
  · exact (ht.add Bits.one).mono (by omega)
  · exact (he.div (tail_size n i)).mono (by omega)

/-- Bit bounds at every position, including all added states and dates. -/
theorem data_size (F : C → Pos → X) (k n : ℕ)
    (t : Node X C ⊕ Fin k) (i : States n) :
    let d := digits (Fintype.card X) (Fintype.card C) k n
    Bits d (prices F k n t i / Fintype.card (States n)) ∧ Bits d (stock F k n t i) ∧
    Bits d (1 / (Fintype.card (States n) : ℝ)) := by
  have sn := state_size n
  dsimp only [digits]
  refine ⟨?_,?_,(Bits.one.div sn).mono (by omega)⟩
  · cases t with
    | inl t => exact ((main_size F n t i).1.div sn).mono (by omega)
    | inr j => exact ((extra_price_size n k j i).div sn).mono (by omega)
  · cases t with
    | inl t => exact (main_size F n t i).2.mono (by omega)
    | inr j => exact extra_supply_size n k j i


/-- Number of bits per unsigned integer after converting the signed input. -/
def signedDigits (v c k n : ℕ) :=
  96*(3*v + 5*c + 3) + 10*n + (k+8)*(k+1) + k + 48

/-- Number of date rows after the signed-to-monotone transformation. -/
theorem signed_dates (k : ℕ) :
    Fintype.card (Node (Copy X C) (Row X C) ⊕ Fin k) ≤
      8*Fintype.card X + 20*Fintype.card C + 8 + k := by
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_right (linear_size (X := X) (C := C)).1 _

theorem signed_data_size (G : C → Pos → X × Bool) (k n : ℕ)
    (t : Node (Copy X C) (Row X C) ⊕ Fin k) (i : States n) :
    let d := signedDigits (Fintype.card X) (Fintype.card C) k n
    Bits d (prices (mono G) k n t i / Fintype.card (States n)) ∧
    Bits d (stock (mono G) k n t i) ∧ Bits d (1 / (Fintype.card (States n) : ℝ)) := by
  have eq : signedDigits (Fintype.card X) (Fintype.card C) k n =
      digits (Fintype.card (Copy X C)) (Fintype.card (Row X C)) k n := by
    simp [Copy,Row,Atom,Fintype.card_sum,Fintype.card_prod,signedDigits,digits]
    omega
  rw [eq]
  exact data_size (mono G) k n t i

/-- Width of a fixed-field encoding of the numerical payload.
Each state carries one probability and each date-state pair carries a
price and a supply. Dimensions and any external framing are excluded. -/
def payload (dates states width : ℕ) := (2*dates+1)*states*2*width

theorem signed_payload_bound (k n : ℕ) :
    payload (Fintype.card (Node (Copy X C) (Row X C) ⊕ Fin k))
        (Fintype.card (States n)) (signedDigits (Fintype.card X) (Fintype.card C) k n) ≤
    (2*(8*Fintype.card X + 20*Fintype.card C + 8 + k)+1)*(3+n)*2*
        (96*(3*Fintype.card X + 5*Fintype.card C + 3) + 10*n + (k+8)*(k+1) + k + 48) := by
  rw [(dimensions k n).2]
  unfold payload signedDigits
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (signed_dates (X := X) (C := C) k)) _)))

end
end Equilibrium.Reductions.N.Large
