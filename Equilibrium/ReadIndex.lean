import Equilibrium.ReadWords

/-! Addressing a literal by two unary indices. -/
namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable {v c : ℕ}

theorem split_at {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    ∃ a b : List α, List.ofFn f = a ++ f i :: b ∧ a.length = i.val ∧
      a.length+1+b.length = n ∧ (∀ r ∈ a, ∃ j, r = f j) ∧ (∀ r ∈ b, ∃ j, r = f j) := by
  let l := List.ofFn f
  have h : i.val < l.length := by simp [l]
  have e : l = l.take i.val ++ f i :: l.drop (i.val+1) := by
    have d := List.take_append_drop i.val l
    rw [List.drop_eq_getElem_cons h] at d
    simpa [l] using d.symm
  have L : (l.take i.val).length = i.val := by rw [List.length_take,min_eq_left h.le]
  have len := congrArg List.length e
  have le : l.length = n := List.length_ofFn
  simp only [List.length_append,List.length_cons] at len
  refine ⟨_,_,e,L,by omega,?_,?_⟩
  · intro r hr
    have he : r ∈ l := by rw [e]; exact List.mem_append_left _ hr
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp he
    exact ⟨j,hj.symm⟩
  · intro r hr
    have he : r ∈ l := by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp he
    exact ⟨j,hj.symm⟩

def Moves (c : C) (a : Word) :=
  ∀ x y z u d, Cost c (s x y (a ++ z) u d []) (s x y z (a.reverse ++ u) d []) (2*a.length)

theorem Moves.append {c e : C} {a b : Word} (h : Moves c a) (g : Moves e b) :
    Moves (c ;; e) (a++b) := by
  intro x y z u d
  rw [List.append_assoc,List.reverse_append,List.append_assoc,List.length_append]
  exact ((h x y (b++z) u d).seq (g _ _ _ _ _)).le (by omega)

def clause (a : Pos → Lit v) := literalWord (a .a) ++ literalWord (a .b) ++ literalWord (a .c)
def triple := (skipLit ;; skipLit) ;; skipLit

theorem lit_moves (a : Lit v) : Moves skipLit (literalWord a) :=
  fun x y z u d => skipLit_ok x y z u d a

theorem clause_moves (a : Pos → Lit v) : Moves triple (clause a) :=
  ((lit_moves _).append (lit_moves _)).append (lit_moves _)

theorem split_clause (g : Pos → Lit v) (j : Pos) :
    ∃ (l : List Word) (r : Word), clause g = l.flatten ++ literalWord (g j) ++ r ∧
       l.length = tag j ∧ ∀ a ∈ l, Moves skipLit a := by
  cases j
  · exact ⟨[],literalWord (g .b) ++ literalWord (g .c),by simp [clause],rfl,by simp⟩
  · refine ⟨[literalWord (g .a)],literalWord (g .c),by simp [clause],rfl,?_⟩
    simpa using lit_moves (g .a)
  · refine ⟨[literalWord (g .a),literalWord (g .b)],[],by simp [clause],rfl,?_⟩
    simp [lit_moves]

def walk (a : C) := Cmd.loop (bit src) (pop ;; a) ;; pop

theorem walk_ok (a : C) (l : List Word) (h : ∀ b ∈ l, Moves a b) (x y z u d : Word) :
    Cost (walk a) (s (unary l.length ++ x) y (l.flatten ++ z) u d [])
      (s x y z (l.flatten.reverse++u) d []) (2*l.length+2*l.flatten.length+2) := by
  have aux (l : List Word) (h : ∀ b ∈ l, Moves a b) (u : Word) :
      Cost (.loop (bit src) (pop ;; a)) (s (unary l.length ++ x) y (l.flatten ++ z) u d [])
       (s (false::x) y z (l.flatten.reverse++u) d []) (2*l.length+2*l.flatten.length+1) := by
    induction l generalizing u with
    | nil => exact Cost.stop rfl
    | cons b l ih =>
      have e := h b (by simp)
      have r := ih (fun q hq => h q (by simp [hq])) (b.reverse ++ u)
      rw [List.length_cons,unarySucc,List.cons_append,List.flatten_cons,List.reverse_append,
        List.append_assoc,List.append_assoc,List.length_append]
      exact (Cost.more (by rfl)
        ((pop_ok _ _ _ _ _ _ _).seq (e _ _ _ _ _)) r).le (by omega)
  exact (aux l h u).seq (pop_ok _ _ _ _ _ _ _)

end Equilibrium.Complexity.Reader
