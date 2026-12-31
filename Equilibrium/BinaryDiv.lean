import Equilibrium.BinaryOps
import Equilibrium.StackIter

/-!
# Binary long division and Euclid's algorithm

A state of division stores the untouched operands, the length of the
unprocessed suffix, and the quotient and remainder of the prefix read so
far. The step moves from the most to the least significant bit. The
divisor-zero case follows Lean's natural-number convention exactly.
-/

namespace Equilibrium.Complexity.BinaryDivision

def pack (q r : ℕ) := pair (digits q) (digits r)

def advance (d q r bit : ℕ) : Word :=
  let v := r+r+bit
  if d ≤ 0 then pack 0 v
  else if d ≤ v then pack (q+q+1) (v-d)
  else pack (q+q) v

theorem advance_ok (m d b : ℕ) (hb : b ≤ 1) :
    advance d (m/d) (m%d) b = pack ((m+m+b)/d) ((m+m+b)%d) := by
  by_cases hd : d ≤ 0
  · have := Nat.eq_zero_of_le_zero hd
    subst d
    simp [advance]
  have pos := Nat.lt_of_not_ge hd
  have rem := Nat.mod_lt m pos
  have id := Nat.mod_add_div m d
  simp only [advance,if_neg hd]
  split
  · rename_i h
    have e : (m+m+b)/d = m/d + m/d + 1 ∧ (m+m+b)%d = m%d + m%d + b - d := by
      apply (Nat.div_mod_unique pos).mpr
      rw [mul_add,mul_add,mul_one]
      omega
    rw [e.1,e.2]
  · have e : (m+m+b)/d = m/d + m/d ∧ (m+m+b)%d = m%d + m%d + b := by
      apply (Nat.div_mod_unique pos).mpr
      rw [mul_add]
      omega
    rw [e.1,e.2]

def bitValue (m k : ℕ) : ℕ :=
  if (digits m)[k]?.getD false then 1 else 0

theorem bitValue_le (m k : ℕ) : bitValue m k ≤ 1 := by
  unfold bitValue
  split <;> decide

theorem take_bit (m k : ℕ) (hk : k < (digits m).length) :
    m/2^k = m/2^(k+1) + m/2^(k+1) + bitValue m k := by
  have h : (digits m)[k]?.getD false = m.testBit k := by
    rw [List.getElem?_eq_getElem hk,Option.getD_some]
    simp only [digits,List.getElem_ofFn]
  rw [bitValue,h,Nat.testBit_to_div_mod,pow_succ,← Nat.div_div_eq_div_mul]
  simp only [decide_eq_true_eq]
  split <;> omega

variable {X : Type} {x : X → Word} {m d q r b : X → ℕ}

theorem bitPT (hm : BN x m) (hk : PN x q) : BN x (fun i => bitValue (m i) (q i)) :=
  BN.choose (hm.word.getBit hk) (BN.const x 1) (BN.const x 0)

theorem advancePT (hd : BN x d) (hq : BN x q) (hr : BN x r) (hb : BN x b) :
    PT x (fun i => advance (d i) (q i) (r i) (b i)) := by
  have hv := BN.add (BN.add hr hr) hb
  have hh := BN.add hq hq
  have z := BN.const x 0
  have a := z.word.both hv.word
  have c := hh.succ.word.both (BN.sub hv hd).word
  have e := hh.word.both hv.word
  simpa only [advance,pack,decide_eq_true_eq] using
    (BN.le hd z).choose a ((BN.le hd hv).choose c e)

def partialResult (m d k : ℕ) := pack ((m/2^k)/d) ((m/2^k)%d)

def frame (m d k : ℕ) :=
  pair (digits m) (pair (digits d) (pair (unary k) (partialResult m d k)))

theorem advance_partial (m d k : ℕ) (hk : k < (digits m).length) :
    advance d ((m/2^(k+1))/d) ((m/2^(k+1))%d) (bitValue m k) = partialResult m d k := by
  rw [advance_ok _ _ _ (bitValue_le _ _),← take_bit m k hk]
  rfl

theorem initial (hm : BN x m) (hd : BN x d) :
    PT x (fun i => frame (m i) (d i) (digits (m i)).length) := by
  have prep := hm.word.both (hd.word.both
    (PT.both hm.length (PT.const x (pack 0 0))))
  apply prep.changeOut
  intro i
  simp only [frame,partialResult,Nat.div_eq_of_lt (digits_lt_pow _),Nat.zero_div,Nat.zero_mod]

variable {k : X → ℕ}

theorem next (hk : ∀ i, k i < (digits (m i)).length) :
    PT (fun i => frame (m i) (d i) (k i+1)) (fun i => frame (m i) (d i) (k i)) := by
  let src (i) := frame (m i) (d i) (k i+1)
  have f := PT.refl src
  unfold src frame partialResult pack at f
  have hm : BN src m := f.left
  have hd : BN src d := f.right.left
  have hn : PN src (fun i => k i + 1) := f.right.right.left
  have hc : PN src k := by
    have one : PN src (fun _ => 1) := PT.const src (unary 1)
    simpa only [Nat.add_sub_cancel] using hn.sub one
  have hq : BN src (fun i => (m i / 2^(k i+1)) / d i) := f.right.right.right.left
  have hr : BN src (fun i => (m i / 2^(k i+1)) % d i) := f.right.right.right.right
  have result : PT src (fun i => partialResult (m i) (d i) (k i)) :=
    (advancePT hd hq hr (bitPT hm hc)).changeOut (fun i => advance_partial _ _ _ (hk i))
  exact hm.word.both (hd.word.both (PT.both hc result))

theorem frame_size (m d k : ℕ) (hk : k ≤ (digits m).length) :
    (frame m d k).length ≤ budget 4 1
      (pair (unary (digits m).length) (frame m d (digits m).length)).length := by
  have p := Nat.div_le_self m (2^k)
  have q := digits_mono ((Nat.div_le_self (m/2^k) d).trans p)
  have r := digits_mono ((Nat.mod_le (m/2^k) d).trans p)
  simp only [frame,partialResult,pack,budget,pow_one,pair,unary,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem divmod (hm : BN x m) (hd : BN x d) :
    PT x (fun i => pack (m i / d i) (m i % d i)) := by
  let n (i : X) := (digits (m i)).length
  let u (i : X) (j : ℕ) := frame (m i) (d i) (n i - j)
  have initial' : PT x (fun i => u i 0) := initial hm hd
  have step : PT (fun p : (i : X) × Fin (n i) => u p.1 p.2.val)
      (fun p => u p.1 (p.2.val+1)) := by
    let k (p : (i : X) × Fin (n i)) := n p.1 - (p.2.val+1)
    have lt (p) : k p < (digits (m p.1)).length := by
      change n p.1 - (p.2.val+1) < n p.1
      have := p.2.isLt
      omega
    have e : (fun p : (i : X) × Fin (n i) => u p.1 p.2.val) =
        fun p => frame (m p.1) (d p.1) (k p+1) := by
      funext p
      have := p.2.isLt
      unfold u k
      congr 1
      omega
    rw [e]
    exact next lt
  have out := PT.trajectory (u:=u) initial' hm.length step 4 1
    (fun i j _ => frame_size _ _ _ (Nat.sub_le _ _))
  simp only [u,n,Nat.sub_self,frame,partialResult,pow_zero,Nat.div_one] at out
  exact out.right.right.right

/-! Each two Euclidean steps cut the first operand by at least half.
After it reaches zero the update leaves the pair fixed. -/

def euclid (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ 0 then p else (p.2 % p.1,p.1)

theorem euclid_gcd (p : ℕ × ℕ) :
    Nat.gcd (euclid p).1 (euclid p).2 = Nat.gcd p.1 p.2 := by
  unfold euclid
  split
  · rfl
  · exact (Nat.gcd_rec _ _).symm

theorem two_steps (p : ℕ × ℕ) : 2*(euclid (euclid p)).1 ≤ p.1 := by
  rcases p with ⟨a,b⟩
  by_cases ha : a ≤ 0
  · simp [euclid,ha,show a = 0 by omega]
  have h := Nat.mod_lt b (by omega : 0 < a)
  by_cases hz : b % a ≤ 0
  · simp only [euclid,ha,hz,if_false,if_true]
    omega
  have pos : 0 < b % a := by omega
  have hq := Nat.div_pos h.le pos
  have hm := Nat.mul_le_mul_left (b%a) hq
  rw [Nat.mul_one] at hm
  have he := Nat.mod_add_div a (b%a)
  have hr := Nat.mod_lt a pos
  simp only [euclid,ha,hz,if_false]
  omega

def state (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | j+1 => euclid (state a b j)

theorem invariant (a b j : ℕ) :
    Nat.gcd (state a b j).1 (state a b j).2 = Nat.gcd a b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [state,euclid_gcd,ih]

theorem state_bound (a b j : ℕ) :
    (state a b j).1 ≤ max a b ∧ (state a b j).2 ≤ max a b := by
  induction j with
  | zero => exact ⟨le_max_left a b,le_max_right a b⟩
  | succ j ih =>
    rw [state,euclid]
    split
    · exact ih
    · exact ⟨(Nat.mod_le _ _).trans ih.2,ih.1⟩

theorem remaining (a b j : ℕ) : (state a b (2*j)).1 * 2^j ≤ a := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    rw [Nat.mul_succ,state,state,pow_succ',← mul_assoc,
      mul_comm (euclid (euclid (state a b (2*j)))).1 2]
    exact (Nat.mul_le_mul_right _ (two_steps _)).trans ih

theorem final_state (a b : ℕ) :
    (state a b (2*(digits a).length)).2 = Nat.gcd a b := by
  have hzero : (state a b (2*(digits a).length)).1 = 0 := by
    by_contra hn
    have e := (Nat.mul_le_mul_right (2^(digits a).length) (Nat.pos_of_ne_zero hn)).trans
      (remaining a b (digits a).length)
    change 1 * 2^(digits a).length ≤ a at e
    rw [one_mul] at e
    exact Nat.not_le_of_lt (digits_lt_pow a) e
  have e := invariant a b (2*(digits a).length)
  rwa [hzero,Nat.gcd_zero_left] at e

def gcdFrame (a b j : ℕ) := pack (state a b j).1 (state a b j).2

theorem gcdFrame_size (a b j : ℕ) : (gcdFrame a b j).length ≤ budget 4 1
    (pair (unary (2*(digits a).length)) (gcdFrame a b 0)).length := by
  have q := digits_mono (state_bound a b j).1
  have r := digits_mono (state_bound a b j).2
  have m : (digits (max a b)).length ≤ (digits a).length + (digits b).length := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  simp only [gcdFrame,state,pack,budget,pow_one,pair,unary,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem gcd_update (a b : X → ℕ) :
    PT (fun i => pack (a i) (b i)) (fun i =>
      pack (euclid (a i,b i)).1 (euclid (a i,b i)).2) := by
  let src (i : X) := pack (a i) (b i)
  have f := PT.refl src
  unfold src pack at f
  have ha : BN src a := f.left
  have hb : BN src b := f.right
  have hr := (divmod hb ha)
  unfold pack at hr
  have h := (BN.le ha (BN.const src 0)).choose f (hr.right.both ha.word)
  apply h.changeOut
  intro i
  simp only [euclid,pack,decide_eq_true_eq]
  split <;> rfl

private theorem gcd_step (a b k : X → ℕ) :
    PT (fun i => gcdFrame (a i) (b i) (k i)) (fun i => gcdFrame (a i) (b i) (k i + 1)) := by
  let p (i) := state (a i) (b i) (k i)
  have hc := gcd_update (fun i => (p i).1) (fun i => (p i).2)
  apply hc.changeOut
  intro i
  rw [gcdFrame,state]

private theorem gcd_finish
    (out : PT x (fun i => gcdFrame (m i) (d i) (2 * (digits (m i)).length))) :
    BN x (fun i => Nat.gcd (m i) (d i)) := by
  unfold gcdFrame pack at out
  have res : BN x (fun i => (state (m i) (d i) (2 * (digits (m i)).length)).2) := out.right
  exact BN.change res (fun i => final_state (m i) (d i))

theorem gcdPT (hm : BN x m) (hd : BN x d) :
    BN x (fun i => Nat.gcd (m i) (d i)) := by
  let u (i : X) (j : ℕ) := gcdFrame (m i) (d i) j
  let n (i : X) := 2*(digits (m i)).length
  have start : PT x (fun i => u i 0) := by
    simpa only [u,gcdFrame,state,pack] using hm.word.both hd.word
  have two : PN x (fun _ => 2) := PT.const x (unary 2)
  have count : PN x n := PN.mul two hm.length
  have step : PT (fun p : (i : X) × Fin (n i) => u p.1 p.2.val)
      (fun p => u p.1 (p.2.val+1)) :=
    gcd_step (X := (i : X) × Fin (n i)) (fun p => m p.1) (fun p => d p.1) (fun p => p.2.val)
  have out := PT.trajectory (u:=u) start count step 4 1 (fun i j _ => gcdFrame_size (m i) (d i) j)
  exact gcd_finish (m := m) (d := d) out

end Equilibrium.Complexity.BinaryDivision

namespace Equilibrium.Complexity.BN

variable {X : Type} {x : X → Word} {m n : X → ℕ}

theorem div (a : BN x m) (b : BN x n) : BN x (fun i => m i / n i) := by
  have h := BinaryDivision.divmod a b
  unfold BinaryDivision.pack at h
  exact h.left

theorem mod (a : BN x m) (b : BN x n) : BN x (fun i => m i % n i) := by
  have h := BinaryDivision.divmod a b
  unfold BinaryDivision.pack at h
  exact h.right

theorem gcd (a : BN x m) (b : BN x n) : BN x (fun i => Nat.gcd (m i) (n i)) :=
  BinaryDivision.gcdPT a b

end Equilibrium.Complexity.BN
