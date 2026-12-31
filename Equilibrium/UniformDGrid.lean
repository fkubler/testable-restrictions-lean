import Equilibrium.UniformDNumber

/-! Explicit path indexing and a fixed maximizing coordinate per node.
The arithmetic of the ranking labels uses only dense loop indices. -/

namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D D.Replication D.RankVerifier D.Node Fintype
variable {v c : ℕ}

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

def grid (F : (RowAt v c) → Pos → (VarAt v c)) (neg : (RowAt v c) → Pos → Bool) : Layout F neg :=
  spaced F neg (3 * Fintype.card (RowAt v c))
    (fun i j => 3 * (rowNumber i).val + tag j) (by
      intro i j
      have := (rowNumber i).isLt
      cases j <;> simp only [tag] <;> omega)

def labels (F : (RowAt v c) → Pos → (VarAt v c)) (neg : (RowAt v c) → Pos → Bool) :
    Lists (grid F neg) := by
  let m := Fintype.card (RowAt v c)
  let N := Fintype.card (VarAt v c)
  let variableNo (x : (VarAt v c)) := (varNumber x).val
  let clauseNo (i : (RowAt v c)) := (rowNumber i).val
  have hv (x) : variableNo x < N := (varNumber x).isLt
  have hc (i) : clauseNo i < m := (rowNumber i).isLt
  have hvi : Function.Injective variableNo := fun _ _ h =>
    (varNumber).injective (Fin.ext h)
  have hci : Function.Injective clauseNo := fun _ _ h =>
    (rowNumber).injective (Fin.ext h)
  let order (i : (RowAt v c)) (j : Pos) := 3 * clauseNo i + tag j
  have bound (i j) : order i j < 3*m := by
    have := hc i
    cases j <;> simp [order,tag] <;> omega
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
      cases j <;> cases l <;> simp [order,tag] at eq <;> omega
    refine ⟨hci hn,?_⟩
    cases j <;> cases l <;> simp [order,tag] at eq ⊢ <;> omega
  · intro i
    apply pack_lt _ (hv _)
    simp only [L,spaced,order,tag]
    split_ifs <;> omega


abbrev Raw (v c : ℕ) := Node (VarAt v c) (RowAt v c)

def top : Raw v c → Fin 3
  | .p .. => 0
  | .q .. => 1
  | .aux .. => 2
  | .occ _ .a => 1
  | .occ _ .b | .occ _ .c => 0

def variableLabel (x : VarAt v c) (m : ℕ) := (varNumber x).val * width v c + m
def masterLabel (x : VarAt v c) (m : ℕ) := m * card (VarAt v c) + (varNumber x).val
def limit (v c : ℕ) := 3 * (card (VarAt v c) * width v c + 3 * card (RowAt v c)) + 3

variable (G : Form v c)
def graphLayout := grid (mono G) (fun _ _ => false)
def graphLists : Lists (graphLayout G) := labels (mono G) (fun _ _ => false)

theorem K_eq : (graphLists G).K = limit v c := rfl
theorem B_eq : (graphLists G).B = variableLabel := rfl
theorem E_eq : (graphLists G).E = masterLabel := rfl
theorem O_eq (r : RowAt v c) : (graphLists G).O r = (rowNumber r).val := rfl
theorem idx_eq (r : RowAt v c) (j : Pos) :
    (graphLayout G).idx r j = address r j := rfl
theorem length_eq (x : VarAt v c) : (graphLayout G).length x = width v c := rfl

abbrev Actual := Subtype (Active (graphLayout G))

instance actualFintype : Fintype (Actual G) := by
  letI : Finite (Actual G) := (graphLists G).finite_dates
  exact Fintype.ofFinite _

instance actualNonempty : Nonempty (Actual G) := ⟨⟨Node.occ (.inr none) .a,trivial⟩⟩

def rankings : Rankings (Actual G) where
  rank t := (graphLists G).rank t.val
  cap t := (graphLists G).cap t.val
  pos t := (graphLists G).pos _ t.property
  inject i a b h := Subtype.ext ((graphLists G).inject _ _ a.property b.property i h)
  own t := (graphLists G).own _ t.property
  top t := top t.val
  last t := by
    rcases t with ⟨(_|_|_|⟨_,j⟩),_⟩ <;> first | rfl | cases j <;> rfl

theorem encode : (∃ x, Feasible (rankings G).economy x ∧ D.GARP (rankings G).economy x) ↔
    Selection.ThreeSAT G := by
  let A := graphLists G
  rw [← monotone_iff]
  change _ ↔ ∃ z, Sat (mono G) (fun _ _ => false) z
  rw [← graph_iff (graphLayout G), ← colorable_subtype _ _ (active_edges (L := graphLayout G))]
  apply (rankings G).four_goods (fun a => A.level a.val)
  · intro a b h
    obtain ⟨ne,hit⟩ := A.sub _ _ h
    exact ⟨fun e => ne (congrArg Subtype.val e),hit⟩
  · intro a b h hn
    exact A.drop _ _ a.property b.property ⟨fun e => h.1 (Subtype.ext e),h.2⟩ hn
  · intro a b h hl
    exact A.rise _ _ h hl

def synthesize (n : ℕ) := fromRankings (rankings G) n

theorem signed_to_general (n : ℕ) :
    let E := synthesize G n
    Selection.ThreeSAT G ↔ Certificates.General E.p E.w E.m E.hp := by
  exact (encode G).symm.trans ((utility_iff (rankings G) n).symm.trans
    (economic_iff (rankings G) n))

end
end Equilibrium.Complexity.UniformD
