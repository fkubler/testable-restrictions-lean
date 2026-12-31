import Equilibrium.ManyGoods

/-!
# Appendix D. Size of the reduction for four or more goods

Build the actual arrays of integer rankings in the proof of lists_exist,
so that their bounds remain visible after taking projections. The bound
counts each numerator and denominator separately, without reducing fractions.
-/

namespace Equilibrium.Reductions.D.RankSize
noncomputable section
open Node Reduction Replication
variable {X C V : Type}

private def place : Pos → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

private theorem pack_lt {a b k i : ℕ} (h : a < b) (hi : i < k) (j : ℕ) :
    a*k + i < b*k + j := by
  have hh := Nat.mul_le_mul_right k (show a+1 ≤ b from h)
  rw [Nat.succ_mul] at hh
  omega

private theorem pack_inj {a b k i j : ℕ} (hi : i < k) (hj : j < k)
    (e : a*k + i = b*k + j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((pack_lt h hi j).ne e).elim
  · subst b; omega
  · exact ((pack_lt h hj i).ne e.symm).elim

def grid [Fintype C] (F : C → Pos → X) (neg : C → Pos → Bool) : Layout F neg :=
  spaced F neg (3 * Fintype.card C)
    (fun i j => 3 * (Fintype.equivFin C i).val + place j) (by
      intro i j
      have := (Fintype.equivFin C i).isLt
      cases j <;> simp [place] <;> omega)

def labels [Fintype X] [Fintype C] (F : C → Pos → X) (neg : C → Pos → Bool) :
    Lists (grid F neg) := by
  let m := Fintype.card C
  let N := Fintype.card X
  let variableNo (x : X) := (Fintype.equivFin X x).val
  let clauseNo (i : C) := (Fintype.equivFin C i).val
  have hv (x) : variableNo x < N := (Fintype.equivFin X x).isLt
  have hc (i) : clauseNo i < m := (Fintype.equivFin C i).isLt
  have hvi : Function.Injective variableNo := fun _ _ h =>
    (Fintype.equivFin X).injective (Fin.ext h)
  have hci : Function.Injective clauseNo := fun _ _ h =>
    (Fintype.equivFin C).injective (Fin.ext h)
  let order (i : C) (j : Pos) := 3 * clauseNo i + place j
  have bound (i j) : order i j < 3*m := by
    have := hc i
    cases j <;> simp [order,place] <;> omega
  let L := spaced F neg (3*m) order bound
  let D := 2*(3*m)
  let K := 3 * (N*D + 3*m) + 3
  change Lists L
  refine {
    K := K
    B := fun x n => variableNo x * D + n
    E := fun x n => n * N + variableNo x
    O := clauseNo
    bs := ?_
    bi := ?_
    ei := ?_
    oi := hci
    bb := ?_
    eb := ?_
    ob := ?_
    attach := ?_
    first := ?_
  }
  · intro x n; omega
  · intro x n y m hx hy h
    obtain ⟨a,b⟩ := pack_inj (k:=D) hx hy h
    exact ⟨hvi a,b⟩
  · intro x n y m _ _ h
    obtain ⟨a,b⟩ := pack_inj (a:=n) (b:=m) (hv x) (hv y) h
    exact ⟨hvi b,a⟩
  · intro x n hn
    have := pack_lt (hv x) (show n < D from hn) 0
    unfold K
    omega
  · intro x n hn
    have hh := pack_lt (show n < D from hn) (hv x) 0
    rw [Nat.mul_comm D N] at hh
    unfold K
    omega
  · intro i
    have := hc i
    unfold K
    omega
  · intro i j k l he
    change 2 * order i j + (if neg i j then 1 else 0) =
      2 * order k l + (if neg k l then 1 else 0) at he
    have eq : order i j = order k l := by split_ifs at he <;> omega
    have hn : clauseNo i = clauseNo k := by
      cases j <;> cases l <;> simp [order,place] at eq <;> omega
    refine ⟨hci hn,?_⟩
    cases j <;> cases l <;> simp [order,place] at eq ⊢ <;> omega
  · intro i
    apply pack_lt _ (hv _)
    simp only [L,spaced,order,place]
    split_ifs <;> omega

def labelLimit (N m : ℕ) := 3 * (N*(6*m) + 3*m) + 3

theorem labelCount [Fintype X] [Fintype C] (F : C → Pos → X) (neg : C → Pos → Bool) :
    (labels F neg).K = labelLimit (Fintype.card X) (Fintype.card C) := by
  change 3 * (Fintype.card X * (2*(3*Fintype.card C)) + 3*Fintype.card C) + 3 = _
  unfold labelLimit
  ring

variable {F : C → Pos → X} {neg : C → Pos → Bool} {L : Layout F neg} (A : Lists L)

private theorem trio {x y z a : ℕ} (g : Fin 3) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    (if g = 0 then x else if g = 1 then y else z) ≤ a := by
  split_ifs <;> assumption

private theorem occ_bound (i : C) (j : Pos) (g : Fin 3) :
    A.rank (occ i j) g ≤ 4*A.K+2 := by
  have b := A.ob i
  have e := A.eb _ _ (L.fits i .a)
  cases j <;> rw [Lists.rank] <;> apply trio g <;> omega

open scoped Classical
private theorem top_bound (x : X) (n : ℕ) (g : Fin 3) :
    (if h : ∃ a : C × Pos, x = F a.1 a.2 ∧ n = L.idx a.1 a.2
      then A.rank (occ h.choose.1 h.choose.2) g else A.K) ≤ 4*A.K+2 := by
  split
  · exact occ_bound _ _ _ _
  · omega


theorem cap_bound (t : Node X C) (ht : Active L t) (g : Fin 3) :
    A.cap t g ≤ 4*A.K + 2 := by
  cases t with
  | aux x n =>
    have hh := A.eb x n ht
    rw [Lists.cap]
    apply trio g
    · exact top_bound A x n 0
    · exact top_bound A x n 1
    · omega
  | p x n =>
    change n+1 < L.length x at ht
    have hh := A.eb x n (by omega)
    have bb := A.bb x n (by omega)
    rw [Lists.cap]
    apply trio g <;> omega
  | q x n =>
    change n+1 < L.length x at ht
    have hh := A.eb x (n+1) ht
    have bb := A.bb x n (by omega)
    rw [Lists.cap]
    apply trio g <;> omega
  | occ i j =>
    have hh := A.eb _ _ (L.fits i .a)
    have bb := A.ob i
    cases j <;> rw [Lists.cap] <;> apply trio g <;> omega

theorem rank_bound (t : Node X C) (ht : Active L t) (g : Fin 3) :
    A.rank t g ≤ 4*A.K + 2 :=
  (A.own t ht g).trans (cap_bound A t ht g)

theorem date_bound (A : Lists L) :
    Nat.card (Subtype (Active L)) ≤ 4*A.K + 3 := by
  let f : Subtype (Active L) → Fin (4*A.K+3) :=
    fun t => ⟨A.rank t.val 0, Nat.lt_succ_of_le (rank_bound A _ t.property _)⟩
  have hh := Nat.card_le_card_of_injective f (fun a b eq =>
    Subtype.ext (A.inject _ _ a.property b.property 0 (congrArg Fin.val eq)))
  simpa using hh


/-- k+1 bits suffice for each integer of a nonnegative rational.
Using an inclusive upper limit simplifies products. -/
def Binary (k : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℕ, a ≤ 2^k ∧ b ≤ 2^k ∧ 0 < b ∧ x = (a:ℝ) / b

namespace Binary
variable {k l : ℕ} {x y : ℝ}

theorem widen (h : Binary k x) (le : k ≤ l) : Binary l x := by
  obtain ⟨a,b,ha,hb,hb',rfl⟩ := h
  have lab := Nat.pow_le_pow_right (show 0 < 2 by decide) le
  exact ⟨a,b,ha.trans lab,hb.trans lab,hb',rfl⟩

theorem nat (a : ℕ) (h : a ≤ 2^k) : Binary k a :=
  ⟨a,1,h,Nat.one_le_two_pow,by decide,by simp⟩

theorem ofNat (a : ℕ) (h : a ≤ k) : Binary k a :=
  nat a (h.trans Nat.lt_two_pow_self.le)

theorem power (a : ℕ) (h : 10*a ≤ k) : Binary k (1000 ^ a) := by
  have hh : 1000 ^ a ≤ (2:ℕ)^k := by
    refine le_trans (Nat.pow_le_pow_left (by decide : 1000 ≤ 2^10) a) ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  simpa using nat _ hh

private theorem product {a b : ℕ} (h : a ≤ 2^k) (j : b ≤ 2^l) :
    a*b ≤ 2^(k+l) := by
  rw [pow_add]
  exact Nat.mul_le_mul h j

theorem mul (h : Binary k x) (j : Binary l y) : Binary (k+l) (x*y) := by
  obtain ⟨a,b,ha,hb,hb',rfl⟩ := h
  obtain ⟨c,d,hc,hd,hd',rfl⟩ := j
  refine ⟨a*c,b*d,product ha hc,product hb hd,Nat.mul_pos hb' hd',?_⟩
  rw [div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]

theorem div (h : Binary k x) (j : Binary l y) (p : 0 < y) : Binary (k+l) (x/y) := by
  obtain ⟨a,b,ha,hb,hb',rfl⟩ := h
  obtain ⟨c,d,hc,hd,hd',rfl⟩ := j
  have hc' : 0 < c := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at p
  refine ⟨a*d,b*c,product ha hd,product hb hc,Nat.mul_pos hb' hc',?_⟩
  rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm,Nat.cast_mul,Nat.cast_mul]

theorem add (h : Binary k x) (j : Binary l y) : Binary (k+l+1) (x+y) := by
  obtain ⟨a,b,ha,hb,hb',rfl⟩ := h
  obtain ⟨c,d,hc,hd,hd',rfl⟩ := j
  refine ⟨a*d+b*c,b*d,?_,?_,Nat.mul_pos hb' hd',?_⟩
  · rw [pow_succ]
    have := product ha hd
    have := product hb hc
    omega
  · exact (product hb hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · push_cast
    have b' : (b:ℝ) ≠ 0 := by positivity
    have d' : (d:ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem sub (h : Binary k x) (j : Binary l y) (p : y ≤ x) : Binary (k+l) (x-y) := by
  obtain ⟨a,b,ha,hb,hb',rfl⟩ := h
  obtain ⟨c,d,hc,hd,hd',rfl⟩ := j
  have b' : 0 < (b:ℝ) := by positivity
  have d' : 0 < (d:ℝ) := by positivity
  have cmp : b*c ≤ a*d := by
    rw [Nat.mul_comm b c]
    exact_mod_cast (div_le_div_iff₀ d' b').mp p
  refine ⟨a*d-b*c,b*d,(Nat.sub_le _ _).trans (product ha hd),product hb hd,
    Nat.mul_pos hb' hd',?_⟩
  rw [Nat.cast_sub cmp]
  push_cast
  field_simp

theorem sq (h : Binary k x) : Binary (k+k) (x^2) := by
  rw [pow_two]
  exact h.mul h

end Binary

/-- A fixed expression tree of small integers, powers and rational
arithmetic. The bit bound grows linearly with the largest rank and n. -/
def budget (m n : ℕ) := 100 + 10*(m+n+1)
def bitLimit (m n : ℕ) := 64*(budget m n + 1)

set_option maxHeartbeats 800000 in
theorem data_bits (R : Rankings V) (m n : ℕ) (t : V)
    (caps : ∀ i, R.cap t i ≤ m) (i : Goods n) :
    Binary (bitLimit m n) (prices n (R.economy.p t) i) ∧
    Binary (bitLimit m n) (supply R.economy n t i) := by
  let k := budget m n
  have large : 100 ≤ k := by unfold k budget; omega
  have extra : n+1 ≤ k := by unfold k budget; omega
  have r (j : Fin 3) : R.rank t j ≤ m := (R.own t j).trans (caps j)
  have size : 10*m ≤ k := by unfold k budget; omega
  have zero : Binary k 0 := by simpa using Binary.ofNat (k:=k) 0 (by omega)
  have one : Binary k 1 := by simpa using Binary.ofNat (k:=k) 1 (by omega)
  have two : Binary k 2 := by simpa using Binary.ofNat (k:=k) 2 (by omega)
  have cent : Binary k 100 := by simpa using Binary.ofNat (k:=k) 100 large
  have old (j : Fin 3) : Binary k (1000 ^ R.rank t j) :=
    Binary.power _ (by have := r j; omega)
  have top (j : Fin 3) : Binary k (1000 ^ R.cap t j) :=
    Binary.power _ (by have := caps j; omega)
  have sm : Binary (5*k+2) (R.small t) := by
    have rr := (Binary.ofNat (R.rank t 0) (k:=k) (by have := r 0; omega)).add one
    exact ((one.add (one.div rr (by positivity))).div cent (by norm_num)).widen (by omega)
  have part (j : Fin 3) : Binary (7*k+2) (R.part t j) :=
    ((sm.mul (old j)).div (top j) (by positivity)).widen (by omega)
  have rem (j l : Fin 3) : Binary (15*k+4) (1 - R.part t j - R.part t l) := by
    have hj := (R.part_range t j).2
    have hl := (R.part_range t l).2
    exact ((one.sub (part j) (by linarith)).sub (part l) (by linarith)).widen (by omega)
  have coef (j : Fin 3) : Binary (15*k+4) (R.coeff t j) := by
    unfold Rankings.coeff Rankings.residual
    split_ifs <;> first | exact rem _ _ | exact sm.widen (by omega)
  have unit (j : Fin 3) : Binary (16*k+4) (R.unit t j) :=
    ((coef j).div (top j) (by positivity)).widen (by omega)
  have z : Binary (16*k+4) (R.z t) := unit 0
  obtain ⟨hz,up⟩ := R.z_bounds t
  have denp : 0 < 1 - (R.z t)^2 := by nlinarith
  have den := one.sub z.sq (by nlinarith)
  have price (j : Fin 4) : Binary (bitLimit m n) (R.prices t j) := by
    change Binary (64*(k+1)) _
    unfold Rankings.prices Rankings.vec
    split_ifs
    · exact z.widen (by omega)
    · exact (unit 1).widen (by omega)
    · exact (unit 2).widen (by omega)
    · exact ((one.sub z (by linarith)).add z.sq).widen (by omega)
  have first (j : Fin 4) : Binary k (R.first t j) := by
    unfold Rankings.first Rankings.vec
    split_ifs <;> first | exact old _ | exact zero
  have second (j : Fin 4) : Binary (51*k+12) (R.second t j) := by
    unfold Rankings.second Rankings.vec
    split_ifs
    · exact ((one.sub (two.mul z) (by linarith)).div den denp).widen (by omega)
    · exact zero.widen (by omega)
    · exact zero.widen (by omega)
    · exact (one.div den denp).widen (by omega)
  cases i with
  | inl j =>
    refine ⟨price j.castSucc,?_⟩
    change Binary (64*(k+1)) _
    exact ((first j.castSucc).add (second j.castSucc)).widen (by omega)
  | inr j =>
    refine ⟨price 3,?_⟩
    have count : Binary k ((n:ℝ)+1) := by simpa using Binary.ofNat (n+1) extra
    change Binary (64*(k+1)) _
    exact (((first 3).add (second 3)).div count (by positivity)).widen (by omega)

/-- The transformation to monotone NAE uses two sign copies of each atom,
two clauses for each original clause, and one clause for each atom. -/
def signedLimit (v c : ℕ) := labelLimit ((v+c+1)*2) (c*2+(v+c+1))

variable [Fintype X] [Fintype C] (G : C → Pos → X × Bool)

def graphLayout := grid (mono G) (fun _ _ => false)
def graphLists : Lists (graphLayout G) := labels (mono G) (fun _ _ => false)

theorem signedLabelCount :
    (graphLists G).K = signedLimit (Fintype.card X) (Fintype.card C) := by
  unfold graphLists
  rw [labelCount]
  simp [signedLimit,Copy,Atom,Row,Fintype.card_prod,Fintype.card_sum]

def signedRankings := (graphLists G).ordinals

/-- All input records in the reduction have a common polynomial bit bound.
The price and stock of each good each take two integers of at most b+1
bits. Both individual incomes are one. The number of dates and b are
given here directly in the sizes of the *signed* input and n extra goods. -/
theorem signed_size (n : ℕ) :
    let K := signedLimit (Fintype.card X) (Fintype.card C)
    let b := bitLimit (4*K+2) n
    let R := signedRankings G
    Finite (Subtype (Active (graphLayout G))) ∧
    Nat.card (Subtype (Active (graphLayout G))) ≤ 4*K+3 ∧
    Fintype.card (Goods n) = 4+n ∧
    (∀ t j, R.rank t j ≤ 4*K+2 ∧ R.cap t j ≤ 4*K+2) ∧
    (∀ t i, 0 < prices n (R.economy.p t) i ∧ 0 < supply R.economy n t i ∧
      Binary b (prices n (R.economy.p t) i) ∧ Binary b (supply R.economy n t i)) ∧
    (Economic R n ↔ Selection.ThreeSAT G) := by
  intro K b R
  let A := graphLists G
  have he : A.K = K := signedLabelCount G
  letI : Finite (Subtype (Active (graphLayout G))) := A.finite_dates
  letI : Fintype (Subtype (Active (graphLayout G))) := Fintype.ofFinite _
  letI : Nonempty (Subtype (Active (graphLayout G))) := ⟨⟨Node.occ (.inr none) .a,trivial⟩⟩
  have caps (t : Subtype (Active (graphLayout G))) (j : Fin 3) : R.cap t j ≤ 4*K+2 := by
    rw [← he]
    exact cap_bound A _ t.property j
  refine ⟨A.finite_dates,?_,dimension n,fun t j => ⟨(R.own t j).trans (caps t j),caps t j⟩,
    fun t i => ⟨prices_positive R n t i,supply_positive R n t i,data_bits R _ _ _ (caps t) i⟩,?_⟩
  · rw [← he]
    exact date_bound A
  · rw [utility_iff, ← monotone_iff]
    exact A.encode

end
end Equilibrium.Reductions.D.RankSize
