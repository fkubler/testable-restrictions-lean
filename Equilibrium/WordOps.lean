import Equilibrium.Product

/-!
# Word operations for polynomial-time maps

Each operation is compiled from a structured command on the original
binary stacks. The clock gives total programs even on malformed pairs.
-/

namespace Equilibrium.Complexity
open Stack Stack.Attach

variable {X : Type*} {x f g : X → Word} {b : X → Bool}

namespace WordOps

private abbrev T := Tape Unit
private def src : T := .inl ()
private def triple (x y z : Word) : Bank T := bank () (init () []) x y z

private theorem start (w : Word) : init src w = triple w [] [] :=
  init_bank () [] w

/-- Linear-time stack programs may leave both scratch tapes occupied. -/
private theorem realize (c : Cmd T) (k : ℕ)
    (h : ∀ j, ∃ u v n, Runs c (triple (x j) [] []) (triple (f j) u v) n ∧
      n ≤ k * ((x j).length + 1)) : PT x f := by
  obtain ⟨p,hp,e⟩ := compilePartial src c k 1
  refine ⟨p,hp,fun j => ?_⟩
  obtain ⟨u,v,n,r,hn⟩ := h j
  rw [← start] at r
  exact e _ _ _ r (by simpa only [budget,pow_one] using hn)

private def copy : Word → Cmd T
  | [] => step () (fun _ _ _ => (.keep,.keep,.keep))
  | a :: w => .seq (copy w) (step () (fun _ _ _ => (.push a,.keep,.keep)))

private theorem copy_ok (w u : Word) :
    Runs (copy w) (triple [] u []) (triple w u []) (w.length+1) := by
  induction w with
  | nil => exact step_ok () (init () []) [] u [] (fun _ _ _ => (.keep,.keep,.keep))
  | cons a w ih =>
    exact .seq ih (step_ok () (init () []) w u [] (fun _ _ _ => (.push a,.keep,.keep)))

private def takeFirst : Cmd T :=
  .seq (saveLeft ()) (.seq (intoZ ()) (backX ()))

private theorem first_ok (u v : Word) :
    Runs takeFirst (triple (pair u v) [] []) (triple u [] v.reverse)
      (4*u.length+3+(2*v.length+1+(2*u.length+1))) := by
  have a := z_ok () (init () []) v u.reverse []
  have d := x_ok () (init () []) [] u.reverse v.reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a d
  exact .seq (saveLeft_ok () (init () []) u v) (.seq a d)

/-- Consume one flag bit and select the appropriate component of the pair. -/
private def select : Cmd T :=
  let pop := step () (fun _ _ _ => (.pop,.keep,.keep))
  .branch (pred ()) (.seq pop takeFirst) (.seq pop (saveLeft ()))

private theorem select_ok (flag : Bool) (u v : Word) :
    ∃ a d n, Runs select (triple (flag :: pair u v) [] [])
      (triple (if flag then u else v) a d) n ∧
      n ≤ 8 * ((flag :: pair u v).length + 1) := by
  have drop := step_ok () (init () []) (flag :: pair u v) [] []
    (fun _ _ _ => (.pop,.keep,.keep))
  cases flag
  · exact ⟨_,_,_,.no rfl (.seq drop (saveLeft_ok () (init () []) u v)),
      by simp [pair,unary]; omega⟩
  · exact ⟨_,_,_,.yes rfl (.seq drop (first_ok u v)),
      by simp [pair,unary]; omega⟩

end WordOps

open WordOps

theorem PT.refl (x : X → Word) : PT x x := by
  refine realize (step () (fun _ _ _ => (.keep,.keep,.keep))) 1 (fun j => ?_)
  exact ⟨_,_,_,step_ok () (init () []) (x j) [] [] (fun _ _ _ => (.keep,.keep,.keep)),
    by omega⟩

theorem PT.const (x : X → Word) (w : Word) : PT x (fun _ => w) := by
  refine realize (.seq (drain ()) (copy w)) (w.length+2) (fun j => ?_)
  have h := drain_ok () (init () []) (x j) [] []
  rw [List.append_nil] at h
  exact ⟨_,_,_,.seq h (copy_ok w (x j).reverse),by rw [mul_add,add_mul]; omega⟩

theorem PT.left (h : PT x (fun j => pair (f j) (g j))) : PT x f := by
  refine h.trans (realize takeFirst 6 (fun j => ?_))
  exact ⟨_,_,_,first_ok (f j) (g j),by simp [pair,unary]; omega⟩

theorem PT.right (h : PT x (fun j => pair (f j) (g j))) : PT x g := by
  refine h.trans (realize (saveLeft ()) 4 (fun j => ?_))
  exact ⟨_,_,_,saveLeft_ok () (init () []) (f j) (g j),by simp [pair,unary]; omega⟩

theorem PT.append (a : PT x f) (d : PT x g) : PT x (fun j => f j ++ g j) := by
  refine (a.both d).trans (realize (.seq (saveLeft ()) (backX ())) 6 (fun j => ?_))
  have h := x_ok () (init () []) (g j) (f j).reverse []
  rw [List.reverse_reverse,List.length_reverse] at h
  exact ⟨_,_,_,.seq (saveLeft_ok () (init () []) (f j) (g j)) h,by simp [pair,unary]; omega⟩

theorem PB.choose (h : PB x b) (a : PT x f) (d : PT x g) :
    PT x (fun j => if b j then f j else g j) := by
  have flag : PT x (fun j => [b j]) := h
  exact (flag.append (a.both d)).trans (realize select 8 (fun j => select_ok (b j) (f j) (g j)))

end Equilibrium.Complexity
