import Equilibrium.Design

/-! Literal lookup tables, dense LPs and output size for the actual
self-delimiting binary encoding. Numeric fields use reduced fractions. -/
namespace Equilibrium.Complexity
noncomputable section
open Certificates Fintype
open scoped Classical

variable {v c d : ℕ} {S H I : Type}

theorem reduced {q : ℚ} (h : Width d q) :
    q.num.natAbs < 2^d ∧ q.den < 2^d := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  rw [← Rat.divInt_eq_div]
  constructor
  · by_cases z : a = 0
    · simp [z,Rat.divInt_eq_div]
    exact lt_of_le_of_lt (Nat.le_of_dvd (Int.natAbs_pos.mpr z)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))) ha
  · have h' := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    rw [Int.natAbs_natCast] at h'
    exact lt_of_le_of_lt (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h') hb'

theorem field_length {q : ℚ} (h : Width d q) : (field q).length ≤ 4*d+7 := by
  have hd {x : ℕ} (e : x < 2^d) : x.log2 ≤ d := by
    by_cases hz : x = 0
    · simp [hz]
    exact ((Nat.log2_lt hz).mpr e).le
  obtain ⟨a,b⟩ := reduced h
  have := hd a
  have := hd b
  simp [field,pair,unary,digits]
  omega

theorem flat_bound {n : ℕ} (L : List Word) (h : ∀ w ∈ L, w.length ≤ n) :
    L.flatten.length ≤ L.length * n := by
  rw [List.length_flatten]
  have e := List.sum_le_card_nsmul (L.map List.length) n (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact h _ hw)
  simpa using e

theorem ofFn_bound {n l : ℕ} (f : Fin l → Word) (h : ∀ i, (f i).length ≤ n) :
    (List.ofFn f).flatten.length ≤ l*n := by
  simpa using flat_bound (n := n) (List.ofFn f) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h i)

theorem vec_bound [Fintype I] {n : ℕ} (f : I → Word) (h : ∀ i, (f i).length ≤ n) :
    (vector f).length ≤ card I*n :=
  ofFn_bound (fun i => f ((equivFin I).symm i)) (fun _ => h _)

theorem matrix_length {J : Type} [Fintype I] [Fintype J] {P : LP I J} (h : P.Fits d) :
    (lpWord P).length ≤ card I+1+(card J+1)+card I*((4*d+7)+card J*(4*d+7)) := by
  unfold lpWord
  rw [List.length_append]
  apply Nat.add_le_add (by simp [unary]; omega)
  apply vec_bound
  intro i
  rw [List.length_append]
  exact Nat.add_le_add (field_length (h.2 i)) (vec_bound _ (fun j => field_length (h.1 i j)))

variable [Fintype S] [Fintype H]
def rowLimit (h s d : ℕ) := s*((4*d+7)+(4*d+7))+h*(4*d+7)

theorem row_length (o : Bool) {p w : S → ℚ} {m : H → ℚ}
    (hp : ∀ i, Width d (p i)) (hw : ∀ i, Width d (w i)) (hm : ∀ a, Width d (m a)) :
    (rowWord o p w m).length ≤ rowLimit (card H) (card S) d := by
  unfold rowWord rowLimit
  rw [List.length_append]
  apply Nat.add_le_add
  · apply vec_bound
    intro i
    rw [List.length_append]
    exact Nat.add_le_add (field_length (hp i)) (field_length (hw i))
  · split
    · exact vec_bound _ (fun i => field_length (hm i))
    · exact Nat.zero_le _

def BoundData (D : Design H S v c) (d : ℕ) :=
  ∀ G, InputWidth d (D.p G) ∧ InputWidth d (D.w G) ∧ InputWidth d (D.m G)

def cellLimit (v c r : ℕ) := c+6+(v+1)*(4*r+2)

theorem cell_length {r : ℕ} (x : Cell v c) (h : ∀ l, (x.out l).length ≤ r) :
    x.code.length ≤ cellLimit v c r := by
  unfold Cell.code cellLimit
  rw [List.length_append]
  apply Nat.add_le_add
  · rcases x.address with _|⟨i,j⟩
    · simp
    · have h' := i.isLt
      cases j <;> simp [unary,tag] <;> omega
  · apply ofFn_bound
    intro i
    have := h (i,true)
    have := h (i,false)
    simp [delimit,unary]
    omega


def tableLimit (v c h s t d : ℕ) :=
  2*(h+s+t+3)+1+(t+1)+t*cellLimit v c (rowLimit h s d)

theorem table_length {D : Design H S v c} (a : Model) {t : ℕ}
    (ht : card D.D ≤ t) (h : BoundData D d) :
    (D.lookup a).code.length ≤ tableLimit v c (card H) (card S) t d := by
  have hc := (D.lookup_size a).1.trans_le ht
  have hs : (D.lookup a).pre.length ≤ card H + card S + t + 3 := by
    simp [Design.lookup,header,unary]
    omega
  unfold Lookup.code tableLimit
  rw [List.length_append]
  apply Nat.add_le_add
  · simp only [delimit,unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  · apply le_trans (flat_bound _ (n := cellLimit v c (rowLimit (card H) (card S) d)) ?_)
    · exact Nat.mul_le_mul_right _ (by simpa using hc)
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    apply cell_length
    intro l
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    let G : Form v c := fun _ _ => l
    exact row_length a.observed ((h G).1 (D.idx G s)) ((h G).2.1 (D.idx G s))
      (fun i => (h G).2.2 i (D.idx G s))


/-- Nonuniform projection to the exact binary market. The table is fixed
before G is supplied. Each cell has one optional input address. -/
def ProjectionBound [Nonempty S] (D : Design H S v c) (a : Model) (t d : ℕ) :=
  ∃ L : Lookup v c, L.cells.length ≤ t ∧
    L.code.length ≤ tableLimit v c (card H) (card S) t d ∧
    ∀ G, L.apply G = Sample.code a (D.sample G) ∧
      (Reductions.Selection.ThreeSAT G ↔ yes (D.sample G) a)

theorem projection [Nonempty S] {D : Family H S} {a : Model}
    (hl : LocalFamily D a) (hf : Faithful D a) {t : ℕ} (ht : card (D v c).D ≤ t)
    (h : BoundData (D v c) d) : ProjectionBound (D v c) a t d :=
  ⟨(D v c).lookup a, ((D v c).lookup_size a).1.trans_le ht,
    table_length a ht h,fun G => ⟨Design.read _ (hl _ _) G,hf v c G⟩⟩

end
end Equilibrium.Complexity
