import Equilibrium.RationalPT
import Equilibrium.StackIter

/-! Division, conditionals and powers with unary exponents. -/
namespace Equilibrium.Complexity
noncomputable section
namespace RQ
variable {X : Type} {x : X → Word} {q r : X → ℚ}

theorem choose {b : X → Bool} (flag : PB x b) (h : RQ x q) (j : RQ x r) :
    RQ x (fun i => if b i then q i else r i) := by
  obtain ⟨a,c,d,ha,hc,hd,e⟩ := h
  obtain ⟨u,v,z,hu,hv,hz,f⟩ := j
  refine ⟨_,_,_,BN.choose flag ha hu,BN.choose flag hc hv,BN.choose flag hd hz, fun i => ?_⟩
  cases h : b i
  · simpa only [h,Bool.false_eq_true,if_false] using f i
  · simpa only [h,if_true] using e i

theorem inv (h : RQ x q) (A : Arithmetic) : RQ x (fun i => (q i)⁻¹) := by
  obtain ⟨a,b,d,ha,hb,hd,e⟩ := h
  let s (i : X) := (a i-b i)+(b i-a i)
  have hs : BN x s := A.add (A.sub ha hb) (A.sub hb ha)
  have den := BN.choose (A.le hs (BN.const _ 0)) (BN.const _ 1) (A.mul hs hs)
  refine ⟨_,_,_,A.mul ha hd,A.mul hb hd,den,fun i => ?_⟩
  by_cases same : a i = b i
  · simp [s,same,(e i).2]
  have pos : 0 < s i := by unfold s; omega
  have sq : (s i : ℚ) * s i = ((a i : ℚ)-b i)^2 := by
    rcases Nat.le_total (a i) (b i) with h|h
    · simp only [s,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; ring
    · simp only [s,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]; ring
  have ne : (a i : ℚ) - b i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast same)
  simp only [decide_eq_false (not_le_of_gt pos),Bool.false_eq_true,if_false,(e i).2,
    Nat.cast_mul,sq,inv_div]
  refine ⟨Nat.mul_pos pos pos,?_⟩
  field_simp
  ring

theorem div (h : RQ x q) (j : RQ x r) (A : Arithmetic) : RQ x (fun i => q i / r i) := by
  simpa only [div_eq_mul_inv] using h.mul (j.inv A) A

theorem sq (h : RQ x q) (A : Arithmetic) : RQ x (fun i => (q i)^2) := by
  simpa only [pow_two] using h.mul h A

theorem power {m : X → ℕ} (hm : PN x m) (b : ℕ) (A : Arithmetic) :
    RQ x (fun i => (b : ℚ) ^ m i) := by
  have val : BN x (fun i => b ^ m i) := by
    unfold BN
    apply PT.trajectory (u:=fun _ j => digits (b^j))
      (PT.const _ (digits (b^0))) hm _ ((digits b).length+1) 1
    · intro i j hj
      have hb := digits_lt_pow b
      have hk : b^j < 2 ^ ((digits b).length*j+1) := by
        have hle : b ^ j ≤ 2 ^ ((digits b).length*j) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left hb.le _
        exact hle.trans_lt (by rw [pow_succ]; have : 0 < 2 ^ ((digits b).length*j) := (by positivity); omega)
      apply (digits_bound (by omega) hk).trans
      have z := Nat.mul_le_mul_left (digits b).length hj
      simp only [budget,pow_one,pair,unary,List.length_append,List.length_replicate,
        List.length_singleton]
      nlinarith
    · let W := (i : X) × Fin (m i)
      let y : W → Word := fun p => digits (b ^ p.2.val)
      have s : BN y (fun p => b ^ p.2.val) := PT.refl y
      exact ((A.mul s (BN.const _ b)).change (fun p => (pow_succ b p.2.val).symm)).word
  simpa only [Nat.cast_pow] using ofNat val

end RQ
end
end Equilibrium.Complexity
