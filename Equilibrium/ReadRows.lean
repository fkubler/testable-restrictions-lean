import Equilibrium.ReadIndex
namespace Equilibrium.Complexity.Reader
open Stack Reductions R
abbrev Item := Word × Word
def enc (p : Item) := delimit p.1 ++ delimit p.2
def rows (l : List Item) := (l.map enc).flatten
theorem rows_cons (a : Item) (l : List Item) : rows (a::l) = enc a ++ rows l := by
  simp [rows]
theorem rows_append (l r : List Item) : rows (l++r) = rows l ++ rows r := by
  simp [rows]

def both (l r : Bool) := grab l ;; grab r
def nextRow := cnt ;; both false false
def chooseRow (b : Bool) := both (!b) b
def select (a : Item) (b : Bool) := if b then a.2 else a.1
variable (x y z u d : Word)
theorem both_ok (p : Item) (l r : Bool) :
    Cost (both l r) (s (enc p ++ x) y z u d [])
      (s x (save r p.2 (save l p.1 y)) z u d []) (4*(enc p).length) := by
  rw [enc,List.append_assoc,List.length_append]
  exact ((grab_ok _ _ _ _ _ _ l).seq (grab_ok _ _ _ _ _ _ r)).le (by omega)

theorem choose_ok (p : Item) (b : Bool) :
    Cost (chooseRow b) (s (enc p ++ x) y z u d [])
      (s x ((select p b).reverse ++ y) z u d []) (4*(enc p).length) := by
  cases b <;> exact both_ok _ _ _ _ _ _ _ _

theorem next_ok (p : Item) :
    Cost nextRow (s (enc p ++ x) y z u (true::d) [])
      (s x y z u d []) (1+4*(enc p).length) :=
  (cnt_ok _ _ _ _ _ _ _).seq (both_ok _ _ _ _ _ _ false false)

def flush := Cmd.loop (live count) nextRow

theorem flush_ok (l : List Item) :
    Cost flush (s (rows l ++ x) y z u (ones l.length) [])
      (s x y z u [] []) (2*l.length+4*(rows l).length+1) := by
  induction l with
  | nil => exact Cost.stop rfl
  | cons p l ih =>
    rw [rows_cons,List.append_assoc,List.length_cons,List.length_append]
    simp only [ones,List.replicate_succ] at ih ⊢
    exact (Cost.more (by rfl) (next_ok _ _ _ _ _ p) ih).le (by omega)

def advance := Cmd.loop (bit formTape) (fwd ;; nextRow) ;; fwd

theorem advance_ok (l : List Item) (n : ℕ) :
    Cost advance (s (rows l ++ x) y (unary l.length ++ z) u (ones (l.length+n)) [])
      (s x y z ((unary l.length).reverse ++ u) (ones n) [])
      (3*l.length+4*(rows l).length+2) := by
  have main (l : List Item) (u : Word) :
      Cost (.loop (bit formTape) (fwd ;; nextRow))
        (s (rows l ++ x) y (unary l.length ++ z) u (ones (l.length+n)) [])
        (s x y (false::z) (ones l.length ++ u) (ones n) [])
        (3*l.length+4*(rows l).length+1) := by
    induction l generalizing u with
    | nil => simp only [List.length_nil,Nat.zero_add]; exact Cost.stop rfl
    | cons p l ih =>
      have h := ih (true::u)
      have e : ones l.length ++ true::u = ones (l.length+1) ++ u := by
        simp [ones,List.replicate_add,List.append_assoc]
      rw [e] at h
      rw [rows_cons,List.append_assoc,List.length_cons,List.length_append,
        unarySucc,List.cons_append,Nat.succ_add]
      have k : ones (l.length+n+1) = true :: ones (l.length+n) := List.replicate_succ
      rw [k]
      exact (Cost.more (by rfl) ((fwd_ok _ _ _ _ _ _ _).seq (next_ok _ _ _ _ _ _)) h).le (by omega)
  have e : (unary l.length).reverse ++ u = false :: (ones l.length ++ u) := by simp [unary,ones]
  rw [e]
  exact (main l u).seq (fwd_ok _ _ _ _ _ _ _)
end Equilibrium.Complexity.Reader
