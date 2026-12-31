import Equilibrium.ProgramCost
import Equilibrium.StackClock
import Equilibrium.ReadCells

/-! A clocked polynomial-time reader for the original binary encoding. -/
namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable {v c : ℕ}

def transfer (finalTape : Bool) : C := .loop (live out) (.step fun h =>
  if finalTape then op (.push (bit out h)) .pop .keep .keep .keep .keep
  else op .keep .pop (.push (bit out h)) .keep .keep .keep)

theorem transfer_ok (x y z : Word) (b : Bool) :
    Cost (transfer b) (s x y z [] [] [])
      (s (save b y x) [] (save (!b) y z) [] [] []) (2*y.length+1) := by
  induction y generalizing x z with
  | nil => simp only [save,List.reverse_nil,List.nil_append,ite_self]; exact Cost.stop rfl
  | cons a y ih =>
    have r := ih (if b then a::x else x) (if b then z else a::z)
    have h : save b y (if b then a::x else x) = save b (a::y) x := by cases b <;> simp [save]
    have g : save (!b) y (if b then z else a::z) = save (!b) (a::y) z := by cases b <;> simp [save]
    rw [h,g] at r
    rw [List.length_cons]
    refine (Cost.more (by rfl) (k := 1) ?_ r).le (by omega)
    apply Cost.step
    funext j; cases j <;> cases b <;> rfl

theorem growth {c : C} {a b : B} {n : ℕ} (h : Runs c a b n) (i : R) :
    (b i).length ≤ (a i).length + n := by
  induction h with
  | step f a =>
    unfold act
    exact Op.length_act _ _
  | stop => omega
  | seq _ _ h g | more _ _ _ h g => omega
  | yes _ _ h | no _ _ h => omega

def start := grab true ;; transfer false ;; grab true ;; build false
def reader := (start ;; allCells) ;; transfer true

theorem start_ok (w : Word) (L : Lookup v c) :
    Cost start (init src (pair w L.code))
      (s (payload L.cells) L.pre.reverse w [] [] [])
      (10*(pair w L.code).length+4) := by
  have he : init src (pair w L.code) = s (delimit w ++ L.code) [] [] [] [] [] := by
    funext j; cases j <;> rfl
  rw [he]
  have a := grab_ok L.code [] [] [] [] w true
  have b := transfer_ok L.code w.reverse [] false
  have g := grab_ok (unary L.cells.length ++ payload L.cells) [] w [] [] L.pre true
  have l := build_ok (payload L.cells) L.pre.reverse w [] [] [] L.cells.length false
  simp only [save,if_true,Bool.not_false,Bool.false_eq_true,if_false,List.append_nil,
    List.reverse_reverse,List.length_reverse] at a b g l
  have ec : L.code = delimit L.pre ++ (unary L.cells.length ++ payload L.cells) :=
    List.append_assoc _ _ _
  rw [← ec] at g
  apply (a.seq (b.seq (g.seq l))).le
  simp only [pair,ec,delimit,unary,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil]
  omega


theorem reader_ok (G : Form v c) (L : Lookup v c) :
    Cost reader (init src (pair (satWord G) L.code))
      (s (L.apply G) [] (satWord G) [] [] [])
      (budget 128 2 (pair (satWord G) L.code).length) := by
  have m := all_ok G L.cells L.pre.reverse
  have h : (answer G L.cells).reverse ++ L.pre.reverse = (L.apply G).reverse :=
    (List.reverse_append).symm
  rw [h] at m
  have p := (start_ok (satWord G) L).seq m
  have r := transfer_ok [] (L.apply G).reverse (satWord G) true
  simp only [save,if_true,Bool.not_true,Bool.false_eq_true,if_false,List.reverse_reverse,
    List.append_nil,List.length_reverse] at r
  let n := (pair (satWord G) L.code).length
  let k := 10*n+4 + (L.cells.length*(16*((satWord G).length+1)+1)+4*(payload L.cells).length+1)
  have size : (L.apply G).length ≤ k := by
    obtain ⟨steps,run,hsteps⟩ := p
    have hg : (L.apply G).reverse.length ≤ ([] : Word).length + steps := growth run out
    rw [List.length_reverse,List.length_nil,zero_add] at hg
    exact hg.trans hsteps
  have hlen : (satWord G).length + L.cells.length + (payload L.cells).length ≤ n := by
    simp only [n,pair,Lookup.code,payload,List.length_append,unary,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  have ub : k ≤ 32*(n+1)^2 := by
    have bound := Nat.mul_le_mul (show L.cells.length ≤ n by omega)
      (show 16*((satWord G).length+1)+1 ≤ 16*(n+1)+1 by omega)
    unfold k
    nlinarith
  apply (p.seq r).le
  change k + (2*(L.apply G).length+1) ≤ 128*(n+1)^2
  have : 0 < (n+1)^2 := by positivity
  omega

/-- The first implementation obligation, for all lookup tables, all
signed formulas and all input dimensions. -/
theorem tableReader : TableReader := by
  obtain ⟨f,hf,h⟩ := compilePartial src reader 128 2
  refine ⟨f,hf,?_⟩
  intro v c L G
  obtain ⟨n,run,bound⟩ := reader_ok G L
  exact h _ _ _ run bound

end Equilibrium.Complexity.Reader
