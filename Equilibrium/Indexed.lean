import Equilibrium.Buckets
import Equilibrium.Worklist
import Equilibrium.SortCost
import Equilibrium.KeyIndex

/-! Indexed sparse graph, actual worklist search, and its economic specification.
The records are sorted once. Binary search gives equal keys the same address,
even if several pairs generated identical bounds. Unused addresses have empty
rows and cannot introduce additional paths. -/
noncomputable section
namespace Equilibrium.Fast
open scoped Classical
open Relation
variable {T : Type*} [Fintype T] [LinearOrder T] (D : Lines T)

def sorted := (SortCost.sort before (keys D)).out
theorem perm : (sorted D).Perm (keys D) := SortCost.perm _ _
theorem order : (sorted D).Pairwise before := SortCost.sorted _ trans total _
theorem member (x : Bound T) : x ∈ sorted D ↔ x ∈ D.graph.vertices :=
  (perm D).mem_iff.trans (key_mem D x)

def addr (x : Bound T) := (KeyIndex.find before (sorted D) x).slot
def space := Finset.range (sorted D).length
def edges := sparse D (sorted D)
def coded := (edges D).map (fun p => (addr D p.1,addr D p.2))
def row := buckets (coded D)
def sources := (roots D).map (addr D)
def forbidden := (stops D).map (addr D)
def run := Worklist.search (row D) (sources D) (space D)
def accept := (forbidden D).all (fun i => decide (i ∉ (run D).marks))

theorem located {x : Bound T} (h : x ∈ D.graph.vertices) : addr D x ∈ space D :=
  Finset.mem_range.mpr (KeyIndex.correct before (fun _ _ => antisymm) (order D)
    ((member D x).mpr h)).1

theorem unique {x y : Bound T} (hx : x ∈ D.graph.vertices) (hy : y ∈ D.graph.vertices)
    (e : addr D x = addr D y) : x = y :=
  KeyIndex.injective before (fun _ _ => antisymm) (order D) ((member D x).mpr hx)
    ((member D y).mpr hy) e

theorem root_iff (i : ℕ) : i ∈ sources D ↔ ∃ t, addr D (D.graph.start t) = i := by
  simp [sources,roots]

theorem closed_roots : ∀ i ∈ sources D, i ∈ space D := by
  intro i hi
  obtain ⟨t,rfl⟩ := (root_iff D _).mp hi
  exact located D (D.graph.memStart t)

theorem endpoints {x y : Bound T} (h : (x,y) ∈ edges D) :
    x ∈ D.graph.vertices ∧ y ∈ D.graph.vertices := by
  have he := sparse_sound D (perm D) (order D) h
  exact ⟨he.1,he.2.1⟩

theorem row_iff (i j : ℕ) : j ∈ row D i ↔
    ∃ x y, (x,y) ∈ edges D ∧ addr D x = i ∧ addr D y = j := by
  simp [row,bucket_mem,coded]

theorem closed_rows : ∀ i ∈ space D, ∀ j ∈ row D i, j ∈ space D := by
  intro i _ j hj
  obtain ⟨x,y,h,_,rfl⟩ := (row_iff D i j).mp hj
  exact located D (endpoints D h).2

def step (i j : ℕ) := j ∈ row D i


theorem decode {x : Bound T} (hx : x ∈ D.graph.vertices) {j : ℕ}
    (p : ReflTransGen (step D) (addr D x) j) :
    ∃ y ∈ D.graph.vertices, addr D y = j ∧ ReflTransGen D.graph.edge x y := by
  induction p with
  | refl => exact ⟨x,hx,rfl,.refl⟩
  | tail _ h ih =>
    obtain ⟨y,hy,eq,py⟩ := ih
    obtain ⟨u,v,e,hu,hv⟩ := (row_iff D _ _).mp h
    obtain rfl := unique D hy (endpoints D e).1 (eq.trans hu.symm)
    exact ⟨v,(endpoints D e).2,hv,py.tail (sparse_sound D (perm D) (order D) e)⟩

theorem encode {x y : Bound T} (p : ReflTransGen D.graph.edge x y) :
    ReflTransGen (step D) (addr D x) (addr D y) := by
  have q := (paths D (perm D) (order D) x y).mpr p
  clear p
  induction q with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail ((row_iff D _ _).mpr ⟨_,_,(bucket_mem _ _ _).mp h,rfl,rfl⟩)

theorem marked {y : Bound T} (hy : y ∈ D.graph.vertices) :
    addr D y ∈ (run D).marks ↔ D.graph.marked y := by
  rw [run, Worklist.correct _ _ _ (closed_roots D) (closed_rows D)]
  constructor
  · rintro ⟨i,hi,p⟩
    obtain ⟨t,rfl⟩ := (root_iff D _).mp hi
    obtain ⟨v,hv,eq,pv⟩ := decode D (D.graph.memStart t) p
    have := unique D hv hy eq
    exact ⟨t, this ▸ pv⟩
  · rintro ⟨t,p⟩
    exact ⟨_,(root_iff D _).mpr ⟨t,rfl⟩,encode D p⟩

theorem correct : accept D = true ↔ D.graph.accepts := by
  simp only [accept, List.all_eq_true, decide_eq_true_eq, forbidden,stops,
    List.forall_mem_map, Finset.mem_toList,Finset.mem_univ,forall_const,System.accepts]
  exact forall_congr' (fun t => not_congr (marked D (D.graph.memStop t)))

theorem economic [Nonempty T] (M : Market T) : accept M.lines = true ↔ M.equilibrium :=
  (correct _).trans M.theorem2

end Equilibrium.Fast
