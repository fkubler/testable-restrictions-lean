import Equilibrium.Reductions

/-!
# The three orders of Appendix D.1

Ranks need not be consecutive. The master list of E nodes can be different
from the variable-path list B. This lets occurrence a be the distinguished x
for every clause at once. The B order is variable-major and the master list
is position-major. Both rankings have polynomially bounded integer labels.
-/

namespace Equilibrium.Reductions.D

noncomputable section

open Node

variable {X C : Type} {F : C → Pos → X} {neg : C → Pos → Bool}

def Active (L : Layout F neg) : Node X C → Prop
  | aux x n => n < L.length x
  | p x n | q x n => n+1 < L.length x
  | occ _ _ => True

/-- Labels for the master list, the blocks of B, and the clauses. -/
structure Lists (L : Layout F neg) where
  K : ℕ
  B : X → ℕ → ℕ
  E : X → ℕ → ℕ
  O : C → ℕ
  bs : ∀ x n, B x (n+1) = B x n + 1
  bi : ∀ x n y m, n < L.length x → m < L.length y → B x n = B y m → x = y ∧ n = m
  ei : ∀ x n y m, n < L.length x → m < L.length y → E x n = E y m → x = y ∧ n = m
  oi : Function.Injective O
  bb : ∀ x n, n < L.length x → 3 * B x n + 2 < K
  eb : ∀ x n, n < L.length x → E x n < K
  ob : ∀ i, 3 * O i + 2 < K
  attach : ∀ i j k l, L.idx i j = L.idx k l → i = k ∧ j = l
  first : ∀ i, E (F i .a) (L.idx i .a) < E (F i .c) (L.idx i .c)

namespace Lists
variable {L : Layout F neg} (D : Lists L)

private def perm : Pos → ℕ | .a => 0 | .b => 2 | .c => 1

private def vec (x y z : ℕ) (g : Fin 3) : ℕ :=
  if g = 0 then x else if g = 1 then y else z

def rank : Node X C → Fin 3 → ℕ
  | aux x n => vec (3*D.B x n+1) (D.K-3*D.B x n) (2*D.K+2*D.E x n+1)
  | p x n => vec (3*D.B x n+3) (D.K-(3*D.B x n+2)) (3*D.B x n+3)
  | q x n => vec (3*D.B x n+2) (D.K-(3*D.B x n+1)) (3*D.B x n+2)
  | occ i .a => vec (D.K+3*D.O i+1) (D.K*2-3*D.O i) (D.K+3*D.O i+1)
  | occ i .b => vec (D.K+3*D.O i+3) (D.K*2-(3*D.O i+2)) (D.K+3*D.O i+3)
  | occ i .c => vec (D.K+3*D.O i+2) (D.K*2-(3*D.O i+1))
      (2*D.K+2*D.E (F i .a) (L.idx i .a)+2)

private def Attach (L : Layout F neg) (x : X) (n : ℕ) :=
  ∃ a : C × Pos, x = F a.1 a.2 ∧ n = L.idx a.1 a.2

private def top (x : X) (n : ℕ) (g : Fin 3) : ℕ := by
  classical
  exact if h : Attach L x n then D.rank (occ h.choose.1 h.choose.2) g else D.K

def cap : Node X C → Fin 3 → ℕ
  | aux x n => vec (D.top x n 0) (D.top x n 1) (2*D.K+2*D.E x n+1)
  | p x n => vec (3*D.B x n+3) (D.K-3*D.B x n) (2*D.K+2*D.E x n+1)
  | q x n => vec (3*D.B x n+4) (D.K-(3*D.B x n+1)) (2*D.K+2*D.E x (n+1)+1)
  | occ i .a => vec (D.K+3*D.O i+3) (D.K*2-3*D.O i)
      (2*D.K+2*D.E (F i .a) (L.idx i .a)+1)
  | occ i .b => vec (D.K+3*D.O i+3) (D.K*2-(3*D.O i+1)) (4*D.K+2)
  | occ i .c => vec (D.K+3*D.O i+2) (D.K*2-3*D.O i) (4*D.K+2)

def level : Node X C → ℕ
  | p _ _ | q _ _ => 0
  | aux x n => D.E x n + 1
  | occ _ _ => D.K + 1

def Hits (s t : Node X C) : Prop := ∀ g, D.rank t g ≤ D.cap s g

private theorem hit (s t : Node X C) : D.Hits s t ↔
    D.rank t 0 ≤ D.cap s 0 ∧ D.rank t 1 ≤ D.cap s 1 ∧ D.rank t 2 ≤ D.cap s 2 := by
  exact ⟨fun h => ⟨h _,h _,h _⟩,fun h g => by fin_cases g; exact h.1; exact h.2.1; exact h.2.2⟩

private theorem occ_bounds (i : C) (j : Pos) :
    D.K < D.rank (occ i j) 0 ∧ D.K < D.rank (occ i j) 1 := by
  have := D.ob i
  cases j <;> simp [rank,vec] <;> omega

private theorem top_bounds (x : X) (n : ℕ) :
    D.K ≤ D.top x n 0 ∧ D.K ≤ D.top x n 1 := by
  classical
  unfold top
  split
  · rename_i h
    exact ⟨(D.occ_bounds _ _).1.le,(D.occ_bounds _ _).2.le⟩
  · exact ⟨le_rfl,le_rfl⟩

private theorem top_attach (i : C) (j : Pos) (g : Fin 3) :
    D.top (F i j) (L.idx i j) g = D.rank (occ i j) g := by
  classical
  have h : Attach L (F i j) (L.idx i j) := ⟨(i,j),rfl,rfl⟩
  unfold top
  rw [dif_pos h]
  obtain ⟨h1,h2⟩ := D.attach _ _ _ _ h.choose_spec.2
  rw [← h1,← h2]


private def Limits : Node X C → Prop
  | aux x n => 3*D.B x n+2 < D.K ∧ D.E x n < D.K
  | p x n | q x n => 3*D.B x n+2 < D.K ∧ D.E x (n+1) < D.K
  | occ i _ => 3*D.O i+2 < D.K ∧ D.E (F i .a) (L.idx i .a) < D.K

private theorem limits (s) (h : Active L s) : D.Limits s := by
  cases s with
  | aux x n => exact ⟨D.bb _ _ h, D.eb _ _ h⟩
  | p x n | q x n =>
    simp only [Active] at h
    exact ⟨D.bb x n (by omega),D.eb x (n+1) h⟩
  | occ i j => exact ⟨D.ob _, D.eb _ _ (L.fits i .a)⟩

private theorem invariant (s) (h : Active L s) :
    (∀ g, 0 < D.rank s g) ∧ D.Hits s s ∧ ∃ g, D.rank s g = D.cap s g := by
  have hh := D.limits s h
  rw [hit]
  cases s with
  | aux x n =>
    have := D.top_bounds x n
    refine ⟨?_,?_,2,rfl⟩
    · intro g; fin_cases g <;> simp [Limits,rank,vec] at hh ⊢
      all_goals omega
    · simp [Limits,rank,cap,vec] at hh ⊢; omega
  | p x n =>
    refine ⟨?_,?_,0,rfl⟩
    · intro g; fin_cases g <;> simp [Limits,rank,vec] at hh ⊢
      all_goals omega
    · simp [Limits,rank,cap,vec] at hh ⊢; omega
  | q x n =>
    refine ⟨?_,?_,1,rfl⟩
    · intro g; fin_cases g <;> simp [Limits,rank,vec] at hh ⊢
      all_goals omega
    · simp [Limits,rank,cap,vec] at hh ⊢; omega
  | occ i j =>
    refine ⟨?_,?_,?_⟩
    · intro g; cases j <;> fin_cases g <;> simp [Limits,rank,vec] at hh ⊢ <;> omega
    · cases j <;> simp [Limits,rank,cap,vec] at hh ⊢ <;> omega
    · cases j
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨0,rfl⟩

set_option maxHeartbeats 1500000 in
theorem inject (s t) (hs : Active L s) (ht : Active L t) (g : Fin 3)
    (eq : D.rank s g = D.rank t g) : s = t := by
  have h1 := D.limits s hs
  have h2 := D.limits t ht
  have same (x n y m) (h : n < L.length x) (g : m < L.length y)
      (e : D.B x n = D.B y m ∨ D.E x n = D.E y m) : x = y ∧ n = m :=
    e.elim (D.bi x n y m h g) (D.ei x n y m h g)
  have lasti (i j) (e : D.E (F i .a) (L.idx i .a) = D.E (F j .a) (L.idx j .a)) : i = j :=
    (D.attach i .a j .a (D.ei _ _ _ _ (L.fits i .a) (L.fits j .a) e).2).1
  cases s <;> cases t <;> simp only [Active,Limits] at h1 h2 hs ht
  all_goals try cases_type* Pos
  all_goals fin_cases g <;> simp [rank,vec] at eq ⊢

  all_goals first
    | omega
    | (apply D.oi; omega)
    | (apply lasti; omega)
    | (apply same <;> omega)

theorem own (s) (hs : Active L s) : D.Hits s s := (D.invariant s hs).2.1
theorem last (s) (hs : Active L s) : ∃ g, D.rank s g = D.cap s g := (D.invariant s hs).2.2
theorem pos (s) (hs : Active L s) : ∀ g, 0 < D.rank s g := (D.invariant s hs).1

private theorem links {s t} (h : Link L s t) : D.Hits s t ∧ D.Hits t s := by
  rw [hit,hit]
  cases h with
  | attach i j =>
    have := D.bb _ _ (L.fits i j)
    have := D.eb _ _ (L.fits i j)
    have := D.ob i
    have := D.first i
    cases j <;> simp [rank,cap,vec,D.top_attach] <;> omega
  | left x n hn =>
    have := D.bb x n (by omega)
    have := D.top_bounds x n
    simp [rank,cap,vec]; omega
  | mid x n hn =>
    have := D.bb x n (by omega)
    simp [rank,cap,vec]; omega
  | right x n hn =>
    have := D.bb x (n+1) hn
    have := D.top_bounds x (n+1)
    have := D.bs x n
    simp [rank,cap,vec]; omega

theorem sub (s t) (h : Edge L s t) : s ≠ t ∧ D.Hits s t := by
  rcases h with h | h | ⟨i,j,rfl,rfl⟩
  · exact ⟨by cases h <;> simp, (D.links h).1⟩
  · exact ⟨by cases h <;> simp, (D.links h).2⟩
  · have := D.ob i
    have := D.eb _ _ (L.fits i .a)
    rw [hit]
    cases j <;> simp [Pos.next,rank,cap,vec] <;> omega

theorem rise (s t) (h : Edge L s t) (lt : D.level s < D.level t) : Edge L t s := by
  rcases h with h|h|⟨i,j,rfl,rfl⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact (lt_irrefl _ lt).elim

private theorem att_eq (x n i j)
    (h : D.Hits (aux x n) (occ i j)) : Edge L (aux x n) (occ i j) := by
  classical
  have hh := D.occ_bounds i j
  have h1 : D.rank (occ i j) 0 ≤ D.top x n 0 := h 0
  have h2 : D.rank (occ i j) 1 ≤ D.top x n 1 := h 1
  unfold top at h1 h2
  split at h1
  · rename_i hq
    rw [dif_pos hq] at h2
    have he := hq.choose_spec
    have rev (r s) : D.rank (occ r s) 0 + D.rank (occ r s) 1 = D.K*3+1 := by
      have := D.ob r
      cases s <;> simp [rank,vec] <;> omega
    have eq := D.inject (occ i j) (occ hq.choose.1 hq.choose.2) trivial trivial 0
      (by have := rev i j; have := rev hq.choose.1 hq.choose.2; omega)
    have ah : aux (C:=C) x n = aux (F hq.choose.1 hq.choose.2)
        (L.idx hq.choose.1 hq.choose.2) := congrArg₂ Node.aux he.1 he.2
    rw [eq,ah]
    exact .inr (.inl (.attach _ _))
  · omega

private theorem occ_occ (i j k l) (h : D.Hits (occ i j) (occ k l))
    (hne : occ (X:=X) i j ≠ occ k l) : Edge L (occ i j) (occ k l) := by
  have h1 := D.ob i
  have h2 := D.ob k
  rw [hit] at h
  have he : i = k := by
    apply D.oi
    cases j <;> cases l <;> simp [rank,cap,vec] at h <;> omega
  subst k
  have he' : l = j.next := by
    cases j <;> cases l <;> simp [Pos.next,rank,cap,vec] at h hne ⊢
    all_goals omega
  subst l
  exact .inr (.inr ⟨i,j,rfl,rfl⟩)

/-- Claim D.3. An extra arrow must strictly lower the level. -/
theorem drop (s t) (hs : Active L s) (ht : Active L t)
    (h : s ≠ t ∧ D.Hits s t) (hn : ¬ Edge L s t) : D.level t < D.level s := by
  obtain ⟨hne,h⟩ := h
  cases s with
  | aux x n =>
    cases t with
    | occ i j => exact (hn (D.att_eq x n i j h)).elim
    | p y m | q y m => simp [level]
    | aux y m =>
      have h2 := h 2
      simp [rank,cap,vec] at h2
      simp [level]
      have hd : D.E x n ≠ D.E y m := by
        intro he
        obtain ⟨rfl,rfl⟩ := D.ei _ _ _ _ hs ht he
        exact hne rfl
      omega
  | occ i j =>
    cases t with
    | occ k l => exact (hn (D.occ_occ i j k l h hne)).elim
    | p y m | q y m => simp [level]
    | aux y m => exact Nat.succ_lt_succ (D.eb _ _ ht)
  | p x n =>
    exfalso
    change n+1 < L.length x at hs
    have bx := D.bb x n (by omega)
    rw [hit] at h
    cases t with
    | occ i j => have := D.occ_bounds i j; simp [cap,vec] at h; omega
    | aux y m =>
      have bym := D.bb y m ht
      simp [rank,cap,vec] at h
      obtain ⟨rfl,rfl⟩ := D.bi x n y m (by omega) ht (by omega)
      exact hn (.inr (.inl (.left x n hs)))
    | p y m =>
      change m+1 < L.length y at ht
      have bym := D.bb y m (by omega)
      simp [rank,cap,vec] at h
      obtain ⟨rfl,rfl⟩ := D.bi x n y m (by omega) (by omega) (by omega)
      exact hne rfl
    | q y m =>
      change m+1 < L.length y at ht
      have bym := D.bb y m (by omega)
      simp [rank,cap,vec] at h
      obtain ⟨rfl,rfl⟩ := D.bi x n y m (by omega) (by omega) (by omega)
      exact hn (.inl (.mid x n hs))
  | q x n =>
    exfalso
    change n+1 < L.length x at hs
    have bx := D.bb x (n+1) hs
    have bsn := D.bs x n
    rw [hit] at h
    cases t with
    | occ i j => have := D.occ_bounds i j; simp [cap,vec] at h; omega
    | aux y m =>
      have bym := D.bb y m ht
      simp [rank,cap,vec] at h
      obtain ⟨rfl,he⟩ := D.bi x (n+1) y m hs ht (by omega)
      subst m
      exact hn (.inl (.right x n hs))
    | p y m =>
      change m+1 < L.length y at ht
      have bym := D.bb y m (by omega)
      simp [rank,cap,vec] at h
      obtain ⟨rfl,rfl⟩ := D.bi x n y m (by omega) (by omega) (by omega)
      exact hn (.inr (.inl (.mid x n hs)))
    | q y m =>
      change m+1 < L.length y at ht
      have bym := D.bb y m (by omega)
      simp [rank,cap,vec] at h
      obtain ⟨rfl,rfl⟩ := D.bi x n y m (by omega) (by omega) (by omega)
      exact hne rfl

end Lists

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

/-- Construct the lists from any finite sets of variables and clauses.
The full path has six positions per clause for each variable. Empty
positions are dummies, so the variable assignment needs no preprocessing. -/
theorem lists_exist [Fintype X] [Fintype C] (F : C → Pos → X) (neg : C → Pos → Bool) :
    ∃ L : Layout F neg, Nonempty (Lists L) := by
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
  have fit (i j) : L.idx i j < D := L.fits i j
  let K := 3 * (N*D + 3*m) + 3
  refine ⟨L, ⟨{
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
  }⟩⟩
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

end
end Equilibrium.Reductions.D
