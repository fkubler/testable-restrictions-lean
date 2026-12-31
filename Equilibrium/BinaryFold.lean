import Equilibrium.BinaryCore

/-!
# Scanning two binary words from their most significant bits

Both words are padded with zero bits. A state on the two prefixes grows
one bit per argument at each iteration. A linear bound on the state word
suffices to apply the clocked iteration theorem.
-/

namespace Equilibrium.Complexity

variable {X : Type} {x : X → Word} {m n k : X → ℕ}

theorem digits_mul (m n : ℕ) :
    (digits (m*n)).length ≤ (digits m).length + (digits n).length := by
  apply digits_bound (by rw [digits_length]; omega)
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (digits_lt_pow m).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (digits_lt_pow n) (by positivity))

theorem digits_add (m n : ℕ) :
    (digits (m+n)).length ≤ (digits m).length + (digits n).length + 1 := by
  apply digits_bound (by omega)
  rw [pow_succ]
  have ml := (digits_lt_pow m).trans_le (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_add_right (digits m).length (digits n).length))
  have nl := (digits_lt_pow n).trans_le (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_add_left (digits n).length (digits m).length))
  omega

theorem digits_get (n k : ℕ) : ((digits n)[k]?).getD false = n.testBit k := by
  rw [digits,List.getElem?_ofFn]
  split
  · rfl
  · rename_i h
    have le : (digits n).length ≤ k := by rw [digits_length]; omega
    rw [Nat.testBit_lt_two_pow ((digits_lt_pow n).trans_le
      (Nat.pow_le_pow_right (by decide) le))]
    rfl

theorem BN.bit (h : BN x n) (j : PN x k) : PB x (fun i => (n i).testBit (k i)) :=
  PT.changeOut (h.word.getBit j) (fun _ => congrArg (fun b => [b]) (digits_get _ _))

theorem BN.isZero (h : BN x n) : PB x (fun i => decide (n i = 0)) := by
  have b := h.bit (k := fun _ => 0) (PT.const x (unary 0))
  have e := h.length.eq (n := fun _ => 1) (PT.const x (unary 1))
  refine PT.changeOut (b.choose (PT.const x [false]) e) (fun i => ?_)
  dsimp only
  by_cases z : n i = 0
  · simp [z,digits_length]
  by_cases one : n i = 1
  · simp [one]
  have lg : 1 ≤ (n i).log2 := (Nat.le_log2 z).mpr (by norm_num; omega)
  have ne : (digits (n i)).length ≠ 1 := by rw [digits_length]; omega
  simp [ne,z]

theorem BN.twice (h : BN x n) : BN x (fun i => 2 * n i) := by
  refine PT.changeOut (h.isZero.choose (PT.const x (digits 0))
    ((PT.const x [false]).append h.word)) (fun i => ?_)
  dsimp only
  by_cases z : n i = 0
  · simp [z]
  simp only [decide_eq_true_eq,z,if_false,List.singleton_append]
  rw [NatField.digits_cons (2*n i) (by omega),
    Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega),show 2*n i/2 = n i by omega]

namespace BinaryFold

def high (n k : ℕ) := n / 2^k

theorem high_step (n k : ℕ) :
    high n k = 2*high n (k+1) + (n.testBit k).toNat := by
  unfold high
  rw [Nat.testBit_to_div_mod,pow_succ,← Nat.div_div_eq_div_mul]
  by_cases e : n / 2^k % 2 = 1
  · simp only [e,decide_true,Bool.toNat_true]; omega
  · simp only [e,decide_false,Bool.toNat_false]; omega

def seed (a b : ℕ) := pair (digits a) (digits b)

theorem high_start (a b : ℕ) :
    high a (seed a b).length = 0 ∧ high b (seed a b).length = 0 := by
  constructor
  · exact Nat.div_eq_of_lt ((digits_lt_pow a).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [seed,pair]; omega)))
  · exact Nat.div_eq_of_lt ((digits_lt_pow b).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp [seed,pair]; omega)))

def frame (f : ℕ → ℕ → Word) (a b k : ℕ) :=
  pair (seed a b) (pair (unary k) (f (high a k) (high b k)))

def Update (f : ℕ → ℕ → Word) :=
  ∀ {Y : Type} (y : Y → Word) (a b : Y → ℕ), PT y (fun i => f (a i) (b i)) →
    ∀ p q : Bool, PT y (fun i => f (2*a i + p.toNat) (2*b i + q.toNat))

private theorem update_bits {f : ℕ → ℕ → Word} (step : Update f)
    (h : PT x (fun i => f (m i) (n i))) {p q : X → Bool} (hp : PB x p) (hq : PB x q) :
    PT x (fun i => f (2*m i + (p i).toNat) (2*n i + (q i).toNat)) := by
  let u := step x m n h
  refine (hp.choose (hq.choose (u true true) (u true false))
    (hq.choose (u false true) (u false false))).changeOut ?_
  intro i
  cases ep : p i <;> cases eq : q i <;> simp [ep,eq]

theorem update_frame {f : ℕ → ℕ → Word} (step : Update f)
    (h : PT x (fun i => frame f (m i) (n i) (k i+1))) :
    PT x (fun i => frame f (m i) (n i) (k i)) := by
  unfold frame seed at h ⊢
  have hm : BN x m := h.left.left
  have hn : BN x n := h.left.right
  have hk : PN x k := by
    have pred : PN x (fun i => k i + 1 - 1) :=
      PN.sub h.right.left (PT.const _ (unary 1))
    simpa only [Nat.add_sub_cancel] using pred
  refine h.left.both (PT.both hk ?_)
  have g := update_bits step (m := fun i => high (m i) (k i+1))
    (n := fun i => high (n i) (k i+1)) h.right.right (hm.bit hk) (hn.bit hk)
  exact g.changeOut fun i => by dsimp only; rw [← high_step,← high_step]


def Bounded (f : ℕ → ℕ → Word) :=
  ∀ a b, (f a b).length ≤ 20 * ((digits a).length + (digits b).length + 1)

private theorem size {f : ℕ → ℕ → Word} (h : Bounded f)
    (a b j : ℕ) :
    let N := (seed a b).length
    (frame f a b (N-j)).length ≤ budget 30 1 (pair (unary N) (frame f a b N)).length := by
  intro N
  have hh := h (high a (N-j)) (high b (N-j))
  have ha := digits_mono (Nat.div_le_self a (2^(N-j)))
  have hb := digits_mono (Nat.div_le_self b (2^(N-j)))
  change (digits (high a (N-j))).length ≤ _ at ha
  change (digits (high b (N-j))).length ≤ _ at hb
  have eq : N = 2*(digits a).length+1+(digits b).length := by
    simp [N,seed,pair,unary]; omega
  simp only [frame,pair,unary,List.length_append,List.length_cons,List.length_nil,
    List.length_replicate,budget,pow_one]
  change  _ ≤ _
  dsimp only [N] at *
  omega

/-- A computation on binary prefixes determined by a fixed update for
each of the four possible next bit pairs. -/
theorem fold {f : ℕ → ℕ → Word} (h : Bounded f) (step : Update f)
    (hm : BN x m) (hn : BN x n) : PT x (fun i => f (m i) (n i)) := by
  let L (i : X) := (seed (m i) (n i)).length
  let u (i : X) (j : ℕ) := frame f (m i) (n i) (L i-j)
  have init : PT x (fun i => u i 0) := by
    refine ((hm.word.both hn.word).both (PT.both (hm.word.both hn.word).length
      (PT.const x (f 0 0)))).changeOut ?_
    intro i
    obtain ⟨p,q⟩ := high_start (m i) (n i)
    simp only [u,frame,L,Nat.sub_zero,p,q]
    rfl
  have num : PN x L := (hm.word.both hn.word).length
  have result : PT x (fun i => u i (L i)) := by
    refine PT.trajectory (u := u) init num ?_ 30 1 (fun i j _ => size h (m i) (n i) j)
    let Y := (i : X) × Fin (L i)
    let y (p : Y) := u p.1 p.2.val
    let k (p : Y) := L p.1 - (p.2.val+1)
    have z : PT y (fun p => frame f (m p.1) (n p.1) (k p+1)) := by
      apply (PT.refl y).changeOut
      intro p
      have ep : p.2.val < L p.1 := p.2.isLt
      dsimp only [y,u,k]
      rw [show L p.1 - (p.2.val+1)+1 = L p.1 - p.2.val by omega]
    exact update_frame step (m := fun p : Y => m p.1) (n := fun p => n p.1) (k := k) z
  simp only [u,frame,Nat.sub_self,high,pow_zero,Nat.div_one] at result
  exact result.right.right

end BinaryFold
end Equilibrium.Complexity
