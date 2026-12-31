import Equilibrium.WordOps
import Equilibrium.StackTabulate
import Equilibrium.MatrixOrder

/-! Indexed tabulation rules for lexicographic products of finite sets. -/
namespace Equilibrium.Complexity.MatrixOrder
variable {X Y Z : Type} {x : X → Word} {y : Y → Word} {z : Z → Word}

theorem pt_lift {f : X → Word} (h : PT x f) (u : Y → X)
    (hu : PT y (fun i => x (u i))) : PT y (fun i => f (u i)) := hu.trans (h.pull u)

theorem pn_lift {f : X → ℕ} (h : PN x f) (u : Y → X)
    (hu : PT y (fun i => x (u i))) : PN y (fun i => f (u i)) := hu.trans (PT.pull h u)

def Index (x : X → Word) {n : X → ℕ} (i : ∀ a, Fin (n a)) :=
  PN x (fun a => (i a).val)

theorem Index.down {n : X → ℕ} {i : ∀ a, Fin (n a)} (hi : Index x i) (u : Y → X)
    (hu : PT y (fun j => x (u j))) : Index y (fun j => i (u j)) := pn_lift hi u hu

theorem chunks_sum {A B : Type} [Fintype A] [Fintype B] (l : Listing A) (r : Listing B)
    (f : A ⊕ B → Word) :
    chunks (l.sum r).items f =
    chunks l.items (fun i => f (.inl i)) ++ chunks r.items (fun j => f (.inr j)) := by
  simp [chunks,Listing.sum,Function.comp_def]

theorem chunks_prod {A B : Type} [Fintype A] [Fintype B] (l : Listing A) (r : Listing B)
    (f : A × B → Word) :
    chunks (l.prod r).items f = chunks l.items (fun i => chunks r.items (fun j => f (i,j))) := by
  change chunks (l.items ×ˢ r.items) f = _
  generalize l.items = k
  induction k with
  | nil => simp [chunks]
  | cons a k ih =>
    simp [chunks,Function.comp_def] at ih ⊢
    rw [ih]

theorem chunks_opt {A : Type} [Fintype A] (l : Listing A) (f : Option A → Word) :
    chunks l.opt.items f = f none ++ chunks l.items (fun i => f (some i)) := by
  simp [chunks,Listing.opt,Function.comp_def]

theorem chunks_bool (f : Bool → Word) :
    chunks Listing.bool.items f = f false ++ f true := by simp [chunks,Listing.bool]


theorem singleLoop {n : X → ℕ} {f : ∀ i, Fin (n i) → Word}
    (hn : PN x n)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Fin (n (u i)), Index y j → PT y (fun i => f (u i) (j i))) :
    PT x (fun i => chunks (finList (n i)).items (f i)) := by
  let W := (i : X) × Fin (n i)
  let src : W → Word := fun t => pair (x t.1) (unary t.2.val)
  have l : PT src (fun i => x i.1) := by
    exact PT.left (f := fun i : W => x i.1) (g := fun i => unary i.2.val) (PT.refl src)
  have r : PT src (fun i => unary i.2.val) := by
    exact PT.right (f := fun i : W => x i.1) (g := fun i => unary i.2.val) (PT.refl src)
  obtain ⟨p,hp,e⟩ := body src (fun t => t.1) l (fun t => t.2) r
  obtain ⟨g,hg,eg⟩ := Poly.tabulate hp
  apply (PT.both hn (PT.refl x)).trans
  refine ⟨g,hg,fun i => ?_⟩
  rw [eg]
  have he (j : Fin (n i)) : p (pair (x i) (unary j.val)) = f i j := e ⟨i,j⟩
  simp [he,chunks,finList,Function.comp_def]

end Equilibrium.Complexity.MatrixOrder
