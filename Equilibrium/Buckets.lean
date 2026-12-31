import Equilibrium.Sparse
noncomputable section
namespace Equilibrium.Fast
open scoped Classical
open Relation
variable {T : Type*}

def buckets {V : Type*} [DecidableEq V] : List (V × V) → V → List V
  | [] => fun _ => []
  | (x,y)::es =>
    let tail := buckets es
    Function.update tail x (y :: tail x)

theorem bucket_mem {V : Type*} [DecidableEq V] (es : List (V × V)) (x y : V) :
    y ∈ buckets es x ↔ (x,y) ∈ es := by
  induction es with
  | nil => simp [buckets]
  | cons p es ih =>
    obtain ⟨i,j⟩ := p
    by_cases h : x = i
    · subst i; simp [buckets, ih]
    · simp [buckets, Function.update_of_ne h, ih, h]

theorem bucket_size {V : Type*} [DecidableEq V] (es : List (V × V)) (D : Finset V) :
    (∑ i ∈ D, (buckets es i).length) ≤ es.length := by
  induction es with
  | nil => simp [buckets]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have step (i : V) : (buckets ((x,y)::es) i).length =
        (buckets es i).length + (if x = i then 1 else 0) := by
      by_cases h : i = x
      · subst i; simp [buckets]
      · simp [buckets, Function.update_of_ne h,Ne.symm h]
    simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq, List.length_cons]
    split <;> omega

variable [Fintype T] (D : Lines T)
def crossArcs := (Finset.univ : Finset (T × T)).toList.flatMap
    (fun p => (D.four p.1 p.2).toList)

theorem arc_mem (e : Arc T) : e ∈ crossArcs D ↔ e ∈ D.graph.arcs := by
  simp [crossArcs,Lines.graph]


theorem cross_size : (crossArcs D).length ≤ 4 * (Fintype.card T)^2 := by
  have aux (l : List (T × T)) :
      (l.flatMap (fun p => (D.four p.1 p.2).toList)).length ≤ 4 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have bound : (D.four a.1 a.2).card ≤ 4 := by
        unfold Lines.four
        dsimp only
        split
        · apply (Finset.card_insert_le _ _).trans
          apply Nat.add_le_add_right
          apply (Finset.card_insert_le _ _).trans
          apply Nat.add_le_add_right
          apply (Finset.card_insert_le _ _).trans
          simp
        · simp
      simp only [List.flatMap_cons, List.length_append,Finset.length_toList,List.length_cons]
      omega
  simpa only [Finset.length_toList,Finset.card_univ,Fintype.card_prod,sq] using
    aux (Finset.univ : Finset (T × T)).toList

def roots := Finset.univ.toList.map D.graph.start
def stops := Finset.univ.toList.map D.graph.stop
def keys := roots D ++ stops D ++ (crossArcs D).map Prod.fst ++ (crossArcs D).map Prod.snd

theorem key_mem (x : Bound T) : x ∈ keys D ↔ x ∈ D.graph.vertices := by
  simp only [keys,roots,stops,List.mem_append,List.mem_map,Finset.mem_toList,
    arc_mem,System.vertices,Finset.mem_union,Finset.mem_image]

theorem keys_size : (keys D).length ≤ 2 * Fintype.card T + 8 * (Fintype.card T)^2 := by
  simp only [keys,roots,stops,List.length_append,List.length_map,Finset.length_toList,
    Finset.card_univ]
  have := cross_size D
  omega

variable [LinearOrder T] {l : List (Bound T)}

def sparse (l : List (Bound T)) := crossArcs D ++ chain l

theorem sparse_sound (perm : l.Perm (keys D)) (hs : l.Pairwise before)
    {x y : Bound T} (h : (x,y) ∈ sparse D l) : D.graph.edge x y := by
  rcases List.mem_append.mp h with e|e
  · have a := (arc_mem D _).mp e
    exact ⟨(D.graph.memArc a).1,(D.graph.memArc a).2,.inl a⟩
  · have ⟨hx,hy,hf⟩ := chain_sound hs e
    exact ⟨(key_mem D x).mp (perm.mem_iff.mp hx),
      (key_mem D y).mp (perm.mem_iff.mp hy),.inr hf⟩


theorem sparse_complete (perm : l.Perm (keys D)) (hs : l.Pairwise before)
    {x y : Bound T} (h : D.graph.edge x y) :
    ReflTransGen (fun i j => (i,j) ∈ sparse D l) x y := by
  rcases h with ⟨hx,hy,e|e⟩
  · exact .single (List.mem_append.mpr (.inl ((arc_mem D _).mpr e)))
  · have p := chain_complete hs (perm.mem_iff.mpr ((key_mem D x).mpr hx))
      (perm.mem_iff.mpr ((key_mem D y).mpr hy)) e
    exact p.mono (fun _ _ h => List.mem_append.mpr (.inr h))

theorem paths (perm : l.Perm (keys D)) (hs : l.Pairwise before) (x y : Bound T) :
    ReflTransGen (fun i j => j ∈ buckets (sparse D l) i) x y ↔
      ReflTransGen D.graph.edge x y := by
  constructor
  · exact ReflTransGen.mono fun _ _ h => sparse_sound D perm hs ((bucket_mem _ _ _).mp h)
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ h ih =>
      exact ih.trans ((sparse_complete D perm hs h).mono
        (fun _ _ u => (bucket_mem _ _ _).mpr u))

end Equilibrium.Fast
