import Equilibrium.ReadChoice
namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable {v c : ℕ}

def cell := Cmd.branch (bit src) (pop ;; seek ;; pickLit ;; reset)
    (pop ;; headerRead ;; fallback ;; reset)
def wordBody (G : Form v c) := (List.ofFn fun i => clause (G i)).flatten
theorem sat_repr (G : Form v c) : satWord G = unary v ++ unary c ++ wordBody G := rfl
theorem sat_size (G : Form v c) : v + c + 2 ≤ (satWord G).length := by
  rw [sat_repr]
  simp [unary]
  omega

variable (G : Form v c)
theorem cell_ok (a : Cell v c) (x y : Word) :
    Cost cell (s (a.code++x) y (satWord G) [] [] [])
      (s x ((a.read G).reverse ++ y) (satWord G) [] [] [])
      (16*((satWord G).length+1)+4*a.code.length) := by
  have h := sat_size G
  have r := repr a
  cases e : a.address with
  | none =>
    rw [e] at r
    change a.code = [false] ++ rows (options a) at r
    have d : a.read G = a.out (0,false) := by simp [Cell.read,e]
    rw [r,d,List.append_assoc,List.singleton_append]
    have b := header_ok (rows (options a)++x) y (wordBody G) v c
    rw [← sat_repr] at b
    have endRun := reset_ok x ((a.out (0,false)).reverse ++ y) (wordBody G)
      ((unary v ++ unary c).reverse) []
    rw [List.reverse_reverse,← sat_repr,List.length_reverse] at endRun
    refine (Cost.no (by rfl) ((pop_ok _ _ _ _ _ _ false).seq
      (b.seq ((fallback_ok _ _ _ _ a).seq endRun)))).le ?_
    simp only [List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
    omega
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [e] at r
    change a.code = (true :: address i j) ++ rows (options a) at r
    have d : a.read G = a.out (G i j) := by simp [Cell.read,e]
    rw [r,d,List.append_assoc,List.cons_append]
    obtain ⟨l,w,hw,b⟩ := seek_ok G i j (rows (options a)++x) y
    have endRun := reset_ok x ((a.out (G i j)).reverse ++ y) w
      ((literalWord (G i j)).reverse ++ l.reverse) []
    rw [← List.reverse_append,List.reverse_reverse,← hw,List.length_reverse,List.reverse_append] at endRun
    refine (Cost.yes (by rfl) ((pop_ok _ _ _ _ _ _ true).seq
      (b.seq ((pick_ok _ _ _ _ a (G i j)).seq endRun)))).le ?_
    have hl := congrArg List.length hw
    simp only [List.length_append,List.length_cons] at hl ⊢
    omega

def payload (l : List (Cell v c)) := (l.map Cell.code).flatten
def answer (l : List (Cell v c)) := (l.map (fun a => a.read G)).flatten
def allCells := Cmd.loop (live src) cell

theorem all_ok (l : List (Cell v c)) (y : Word) :
    Cost allCells (s (payload l) y (satWord G) [] [] [])
      (s [] ((answer G l).reverse ++ y) (satWord G) [] [] [])
      (l.length * (16*((satWord G).length+1)+1) + 4*(payload l).length + 1) := by
  induction l generalizing y with
  | nil => simp only [List.length_nil,zero_mul,zero_add]; exact Cost.stop rfl
  | cons a l ih =>
    have t : live src (tops (s (a.code++payload l) y (satWord G) [] [] [])) = true := by
      rw [repr]
      cases a.address <;> rfl
    have hp : payload (a::l) = a.code ++ payload l := by simp [payload]
    have ha : answer G (a::l) = a.read G ++ answer G l := by simp [answer]
    rw [ha,hp,List.reverse_append,List.append_assoc,List.length_cons,
      Nat.succ_mul,List.length_append]
    exact (Cost.more t (cell_ok G a _ _) (ih _)).le (by omega)

end Equilibrium.Complexity.Reader
