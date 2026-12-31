import Equilibrium.FourGoods

/-! Removing isolated vertices does not change the coloring criterion.
This separates the finite set of actual dates from the ambient path indices. -/
namespace Equilibrium.Reductions

variable {V : Type} (R : V → V → Prop) (P : V → Prop)

private theorem lift_walk {a b : Subtype P} (c : V → Bool) (h : Bool)
    (w : Walk (MonoEdge (fun i j : Subtype P => R i j) (fun i => c i) h) a b) :
    Walk (MonoEdge R c h) a.val b.val := by
  induction w with
  | one e => exact .one e
  | more e _ ih => exact .more e ih

private theorem restrict_walk (live : ∀ i j, R i j → P i ∧ P j)
    (c : Subtype P → Bool) (d : V → Bool) (agree : ∀ i hi, c ⟨i,hi⟩ = d i)
    {a b : V} (ha : P a) (hb : P b) (h : Bool) (w : Walk (MonoEdge R d h) a b) :
    Walk (MonoEdge (fun i j : Subtype P => R i j) c h) ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction w with
  | one e => exact .one ⟨e.1,(agree _ ha).trans e.2.1,(agree _ hb).trans e.2.2⟩
  | more e _ ih =>
    have hy := (live _ _ e.1).2
    exact .more ⟨e.1,(agree _ ha).trans e.2.1,(agree _ hy).trans e.2.2⟩ (ih hy hb)

theorem colorable_subtype (live : ∀ i j, R i j → P i ∧ P j) :
    Colorable (fun i j : Subtype P => R i j) ↔ Colorable R := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    let d (i : V) := if hi : P i then c ⟨i,hi⟩ else false
    have agree (i) (hi : P i) : c ⟨i,hi⟩ = d i := by simp [d,hi]
    refine ⟨d,fun h i w => ?_⟩
    obtain ⟨j,e⟩ := w.first
    have hi := (live i j e.1).1
    exact hc h ⟨i,hi⟩ (restrict_walk R P live c d agree hi hi h w)
  · rintro ⟨c,hc⟩
    exact ⟨fun i => c i, fun h i w => hc h i.val (lift_walk R P c h w)⟩

end Equilibrium.Reductions
