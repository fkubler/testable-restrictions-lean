import Equilibrium.ReadRows
import Equilibrium.ReadSeek

/-! One address lookup, one selected row, and restoration of the SAT tape. -/
namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable {v c : ℕ}
def options (a : Cell v c) := List.ofFn (fun i : Idx v => (a.out (i,false),a.out (i,true)))

theorem repr (a : Cell v c) : a.code =
    a.address.elim [false] (fun ij => true :: address ij.1 ij.2) ++ rows (options a) := by
  simp [Cell.code,rows,options,Function.comp_def,enc,address]

def pick (b : Bool) := fwd ;; advance ;; chooseRow b ;; flush
def pickLit := Cmd.branch (bit formTape) (pick true) (pick false)
def fallback := chooseRow false ;; flush

variable (x y z u : Word)
theorem pick_ok (a : Cell v c) (q : Lit v) :
    Cost pickLit (s (rows (options a) ++ x) y (literalWord q ++ z) u (ones v) [])
      (s x ((a.out q).reverse ++ y) z ((literalWord q).reverse ++ u) [] [])
      (4*(rows (options a)).length+3*v+6) := by
  obtain ⟨i,b⟩ := q
  obtain ⟨l,r,h,hl,hr,_,_⟩ := split_at
    (fun j : Idx v => (a.out (j,false),a.out (j,true))) i
  let p : Item := (a.out (i,false),a.out (i,true))
  have er : rows (options a) = rows l ++ (enc p ++ rows r) := by
    unfold options
    rw [h,rows_append,rows_cons]
  have e : l.length + r.length = v := by omega
  have E := advance_ok ((enc p ++ rows r) ++ x) y (z) (b::u) l r.length
  rw [e,hl,← List.append_assoc,← er] at E
  have sel := choose_ok (rows r ++ x) y z ((unary i.val).reverse ++ b::u) (ones r.length) p b
  rw [← List.append_assoc] at sel
  have q := (fwd_ok _ _ _ _ _ _ b).seq (E.seq (sel.seq (flush_ok _ _ _ _ r)))
  have se : select p b = a.out (i,b) := by cases b <;> rfl
  rw [se] at q
  have d : (literalWord (i,b)).reverse ++ u = (unary i.val).reverse ++ b::u := by simp [literalWord]
  rw [d]
  have he : (rows (options a)).length = (rows l).length + ((enc p).length+(rows r).length) := by
    rw [er,List.length_append,List.length_append]
  cases b
  · exact (Cost.no (by rfl) q).le (by omega)
  · exact (Cost.yes (by rfl) q).le (by omega)


theorem fallback_ok (a : Cell v c) :
    Cost fallback (s (rows (options a) ++ x) y z u (ones v) [])
      (s x ((a.out (0,false)).reverse ++ y) z u [] []) (4*(rows (options a)).length+2*v+1) := by
  unfold options Idx
  rw [List.ofFn_succ,rows_cons,List.append_assoc,List.length_append]
  have e := flush_ok x ((a.out (0,false)).reverse ++ y) z u
    (List.ofFn fun i : Fin v => (a.out (i.succ,false),a.out (i.succ,true)))
  rw [List.length_ofFn] at e
  exact ((choose_ok _ _ _ _ _ (a.out (0,false),a.out (0,true)) false).seq e).le (by omega)

end Equilibrium.Complexity.Reader
