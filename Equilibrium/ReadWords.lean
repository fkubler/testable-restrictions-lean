import Equilibrium.ReadBasic

namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable (x y z u d : Word)

def save (keep : Bool) (a y : Word) : Word := if keep then a.reverse ++ y else y

theorem pull_ok (a : Word) (keep : Bool) :
    Cost (.loop (live len) (pull keep)) (s (a++x) y z u d (ones a.length))
      (s x (save keep a y) z u d []) (2*a.length+1) := by
  induction a generalizing y with
  | nil => cases keep <;> exact Cost.stop rfl
  | cons b a ih =>
    rw [List.cons_append,List.length_cons]
    have r := ih (if keep then b::y else y)
    have h : save keep a (if keep then b::y else y) = save keep (b::a) y := by
      cases keep <;> simp [save]
    rw [h] at r
    simp only [ones,List.replicate_succ] at r ⊢
    refine (Cost.more (by rfl) (k := 1) ?_ r).le (by omega)
    apply Cost.step
    funext i; cases i <;> cases keep <;> rfl

def grab (keep : Bool) : C := build true ;; .loop (live len) (pull keep)
theorem grab_ok (a : Word) (keep : Bool) :
    Cost (grab keep) (s (delimit a ++ x) y z u d [])
      (s x (save keep a y) z u d []) (4*(delimit a).length) := by
  unfold delimit
  rw [List.append_assoc]
  have h := build_ok (a++x) y z u d [] a.length true
  simp only [if_true,List.append_nil] at h
  refine (h.seq (pull_ok _ _ _ _ _ a keep)).le ?_
  simp only [List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
  omega

def reset : C := .loop (live back) (.step (fun h =>
    op .keep .keep (.push (bit back h)) .pop .keep .keep))

theorem reset_ok :
    Cost reset (s x y z u d []) (s x y (u.reverse++z) [] d []) (2*u.length+1) := by
  induction u generalizing z with
  | nil => exact Cost.stop rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine (Cost.more (by rfl) (k := 1) ?_ (ih (b::z))).le (by omega)
    apply Cost.step
    funext i; cases i <;> rfl

def prefixRead (record : Bool) : C :=
  .loop (bit formTape) (.step fun _ =>
    op .keep .keep .pop (.push true) (if record then .push true else .keep) .keep) ;; fwd


theorem prefix_ok (n : ℕ) (record : Bool) :
    Cost (prefixRead record) (s x y (unary n ++ z) u d [])
      (s x y z ((unary n).reverse ++ u) (if record then ones n ++ d else d) []) (2*n+2) := by
  have main (u d : Word) (n : ℕ) :
      Cost (.loop (bit formTape) (.step fun _ =>
        op .keep .keep .pop (.push true) (if record then .push true else .keep) .keep))
        (s x y (unary n ++ z) u d [])
        (s x y (false::z) (ones n ++ u) (if record then ones n ++ d else d) []) (2*n+1) := by
    induction n generalizing u d with
    | zero => cases record <;> exact Cost.stop rfl
    | succ n ih =>
      rw [unarySucc,List.cons_append]
      have r := ih (true::u) (if record then true::d else d)
      have hd : (if record then ones n ++ (if record then true::d else d) else
          if record then true::d else d) = (if record then ones (n+1) ++ d else d) := by
        cases record <;> simp [ones,List.replicate_add,List.append_assoc]
      have hu : ones n ++ true::u = ones (n+1) ++ u := by
        simp [ones,List.replicate_add,List.append_assoc]
      rw [hd,hu] at r
      refine (Cost.more (by rfl) (k := 1) ?_ r).le (by omega)
      apply Cost.step
      funext i; cases i <;> cases record <;> rfl
  have e : (unary n).reverse ++ u = false :: (ones n ++ u) := by simp [unary,ones]
  rw [e]
  exact (main u d n).seq (fwd_ok _ _ _ _ _ _ _)

def skipLit := fwd ;; prefixRead false

theorem skipLit_ok {v : ℕ} (a : Lit v) :
    Cost skipLit (s x y (literalWord a ++ z) u d [])
      (s x y z ((literalWord a).reverse ++ u) d []) (2*(literalWord a).length) := by
  have r := prefix_ok x y z (a.2 :: u) d a.1.val false
  simp only [Bool.false_eq_true,if_false] at r
  have e : (literalWord a).reverse ++ u = (unary a.1.val).reverse ++ a.2 :: u := by
    simp [literalWord]
  rw [e]
  refine ((fwd_ok _ _ _ _ _ _ _).seq r).le ?_
  simp [literalWord,unary]
  omega

end Equilibrium.Complexity.Reader
