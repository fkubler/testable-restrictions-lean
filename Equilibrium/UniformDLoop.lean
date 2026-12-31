import Equilibrium.UniformD

/-! Generating the entire table for Appendix D from a computation of a
single observation on a known block with a fixed input sign. -/
namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D MatrixOrder
variable {X Y : Type} {x : X → Word} {y : Y → Word} {v c : X → ℕ}

inductive Block (x : X → Word) {v c : X → ℕ} : ((i : X) → Date (v i) (c i)) → Prop
  | path (a : ∀ i, VarAt (v i) (c i)) (ha : Var x a)
      (m : ∀ i, Path (v i) (c i)) (hm : Index x m) (b : Bool) :
      Block x (v:=v) (c:=c) (fun i => .inl (a i,m i,b))
  | aux (a : ∀ i, VarAt (v i) (c i)) (ha : Var x a)
      (r : ∀ i, RowAt (v i) (c i)) (hr : Cl x r) (j : Pos) (b : Bool) :
      Block x (v:=v) (c:=c) (fun i => .inr (.inl (a i,r i,j,b)))
  | occ (r : ∀ i, RowAt (v i) (c i)) (hr : Cl x r) (j : Pos) :
      Block x (v:=v) (c:=c) (fun i => .inr (.inr (r i,j)))

variable {t : ∀ i, Date (v i) (c i)}

theorem Block.down (ht : Block x t) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Block y (fun i => t (u i)) := by
  cases ht with
  | path _ ha _ hm b => exact .path _ (ha.down u hu) _ (hm.down u hu) b
  | aux _ ha _ hr j b => exact .aux _ (ha.down u hu) _ (hr.down u hu) j b
  | occ _ hr j => exact .occ _ (hr.down u hu) j

theorem Block.addr (ht : Block x t) : PT x (fun i => Mono.addr (query (t i))) := by
  cases ht with
  | path => exact PT.const x [false]
  | aux _ _ _ hr j b =>
    cases b
    · exact hr.query j
    · exact PT.const x [false]
  | occ _ hr _ => exact hr.query .a

private theorem loopPT (hv : PN x v) (hc : PN x c)
    (f : ∀ i, Date (v i) (c i) → Word)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ t : ∀ i, Date (v (u i)) (c (u i)), Block y t → PT y (fun i => f (u i) (t i))) :
    PT x (fun i => chunks (explicit (v i) (c i)).items (f i)) := by
  simp only [explicit,slots,chunks_sum,chunks_prod,chunks_bool]
  refine PT.append ?_ (PT.append ?_ ?_)
  · apply varLoop hv hc
    intro Y y u hu a ha
    apply singleLoop ((pn_lift (widthPT hv hc) u hu).sub (numPT y 1))
    intro Z z w hw m hm
    have e := pt_lift hu w hw
    exact (body z (u ∘ w) e _ (.path _ (ha.down w hw) _ hm false)).append
      (body z (u ∘ w) e _ (.path _ (ha.down w hw) _ hm true))
  · apply varLoop hv hc
    intro Y y u hu a ha
    apply rowLoop (pn_lift hv u hu) (pn_lift hc u hu)
    intro Z z w hw r hr
    apply Uniform.fixedPT positions.items
    intro j
    have e := pt_lift hu w hw
    exact (body z (u ∘ w) e _ (.aux _ (ha.down w hw) _ hr j false)).append
      (body z (u ∘ w) e _ (.aux _ (ha.down w hw) _ hr j true))
  · apply rowLoop hv hc
    intro Y y u hu r hr
    apply Uniform.fixedPT positions.items
    intro j
    exact body y u hu _ (.occ r hr j)

theorem blocksPrepare (n : ℕ)
    (body : ∀ {Y : Type} (y : Y → Word) (v c : Y → ℕ), PN y v → PN y c →
      ∀ t : (i : Y) → Date (v i) (c i), Block y t →
        ∀ l : (i : Y) → Idx (v i), Index y l →
          ∀ b : Bool, PT y (fun i => (cell n (t i)).out (l i,b))) :
    Prepare (design n) .general := by
  apply prepare_of_lookupPT
  intro X x v c hv hc
  apply Mono.encode _ _ (countPT n hv hc)
  simp only [cell_lookup,chunks,List.map_map]
  apply loopPT hv hc (fun i t => (cell n t).code)
  intro Y y u hu t ht
  apply cellPT (fun i => cell n (t i)) (pn_lift hv u hu) ht.addr
  intro Z z w hw l hl b
  exact body z _ _ (pn_lift (pn_lift hv u hu) w hw) (pn_lift (pn_lift hc u hu) w hw)
    _ (ht.down w hw) l hl b

end
end Equilibrium.Complexity.UniformD
