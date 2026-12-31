import Equilibrium.ThreePartition

/-! Claim Q.2. Integer feasibility and the numerical bound for both actual
supplies. The two floor or ceiling formulas have a common proof because
each adjustment is an integral multiple of the second price. -/
namespace Equilibrium.ThreePartition
noncomputable section

def BoundedInt (L x : ℝ) := 0 < x ∧ x ≤ L ∧ ∃ z : ℤ, x = z

def rounded (M S C t : ℝ) (even : Bool) :=
  if even then evenW M S C t / M else oddW M S C t / M

theorem rounded_eq (M S C t : ℝ) (e : Bool) (hp : 0 < M) :
    ∃ z : ℤ, M * rounded M S C t e = M*S + (M-t)*z := by
  cases e
  · refine ⟨⌊M*(C-S)/(M-t)⌋+1,?_⟩
    simp [rounded,oddW,mul_div_cancel₀ _ hp.ne']
  · refine ⟨⌈M*C/t⌉-1,?_⟩
    simp [rounded,evenW,mul_div_cancel₀ _ hp.ne']

theorem integer_supplies {M t S C W : ℝ} (ht : 1 ≤ t) (hd : 1 ≤ M-t) (hc : 0 < C)
    (hs : C < S) (lo : C < W) (hi : W < S + (M-t)/t*C)
    (z : ∃ k : ℤ, M*W = M*S + (M-t)*k)
    (hz : ∃ x y s : ℤ, M = x ∧ t = y ∧ S = s) :
    BoundedInt (M^2*S) (M*W) ∧ BoundedInt (M^2*S) ((M^2*S - t*(M*W))/(M-t)) := by
  have ht' : 0 < t := by linarith
  have hd' : 0 < M-t := by linarith
  have hm : 0 < M := by linarith
  have hw : 0 < M*W := mul_pos hm (hc.trans lo)
  have he : t*(M*W) < M^2*S := by
    have h : W < S + (M-t)/t*S :=
      hi.trans (add_lt_add_left (mul_lt_mul_of_pos_left hs (div_pos hd' ht')) _)
    have h' : W*t < M*S := by
      have q := mul_lt_mul_of_pos_right h ht'
      field_simp [ht'.ne'] at q
      linarith
    nlinarith only [mul_lt_mul_of_pos_left h' hm]
  have hv := div_pos (sub_pos.mpr he) hd'
  obtain ⟨k,hk⟩ := z
  obtain ⟨x,y,s,ex,ey,es⟩ := hz
  have ev : (M^2*S - t*(M*W))/(M-t) = M*S-t*k := by
    apply (div_eq_iff hd'.ne').mpr
    rw [hk]
    ring
  refine ⟨⟨hw,?_,x*s+(x-y)*k,?_⟩,⟨hv,?_,x*s-y*k,?_⟩⟩
  · exact (le_mul_of_one_le_left hw.le ht).trans he.le
  · rw [hk,ex,ey,es]
    push_cast
    rfl
  · apply (div_le_iff₀ hd').mpr
    have hpos : 0 < M^2*S := (mul_pos ht' hw).trans he
    exact (sub_le_self _ (mul_pos ht' hw).le).trans (le_mul_of_one_le_right hpos.le hd)
  · rw [ev,ex,ey,es]
    push_cast
    rfl

end
end Equilibrium.ThreePartition
