import Equilibrium.WordOps
import Equilibrium.ReadField

/-! Arithmetic and addressing in unary on the binary stack machine.
All words have the same delimiters as the market and SAT encoders. -/
namespace Equilibrium.Complexity
open Stack Reader Reader.R
variable {X : Type*} {x w : X → Word} {m n : X → ℕ}

namespace UnaryOps

private theorem compileWord {f : X → Word} (c : C) (a b : ℕ)
    (h : ∀ i, ∃ t, Cost c (s (x i) [] [] [] [] []) t (budget a b (x i).length) ∧ t src = f i) :
    PT x f := by
  obtain ⟨p,hp,e⟩ := compilePartial src c a b
  refine ⟨p,hp,fun i => ?_⟩
  obtain ⟨t,⟨k,r,hk⟩,et⟩ := h i
  have start : init src (x i) = s (x i) [] [] [] [] [] := by funext j; cases j <;> rfl
  rw [← start] at r
  exact (e _ _ _ r hk).trans et

private theorem readSize (n : ℕ) (u : Word) :
    Cost (build true) (s (unary n ++ u) [] [] [] [] []) (s u [] [] [] [] (ones n))
      (2*n+2) := by
  simpa only [if_true,List.append_nil] using build_ok u [] [] [] [] [] n true

private def pushOnes : C := .loop (live len) (.step (fun _ =>
  op (.push true) .keep .keep .keep .keep .pop))

private theorem pushOnes_ok (n : ℕ) (u : Word) :
    Cost pushOnes (s u [] [] [] [] (ones n)) (s (ones n ++ u) [] [] [] [] []) (2*n+1) := by
  induction n generalizing u with
  | zero => exact Cost.stop rfl
  | succ n ih =>
    rw [show ones (n+1) ++ u = ones n ++ true::u by
      simp [ones,List.replicate_add,List.append_assoc],
      show ones (n+1) = true::ones n by simp [ones,List.replicate_succ]]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih (true::u))).le (by omega)
    apply Cost.step; funext j; cases j <;> rfl

private theorem addWords (a : PN x m) (b : PN x n) : PN x (fun i => m i + n i) := by
  apply (PT.append a b).trans
  apply compileWord (build true ;; pushOnes) 5 1
  intro i
  have h := (readSize (m i) (unary (n i))).seq (pushOnes_ok (m i) (unary (n i)))
  refine ⟨_,h.le (by simp [budget,unary]; omega),?_⟩
  change ones (m i) ++ unary (n i) = _
  simp only [unary,ones,List.replicate_add,List.append_assoc]

private def seek : C := .loop (live len) (pull false)

private theorem seek_ok (k : ℕ) (u : Word) :
    Cost seek (s u [] [] [] [] (ones k)) (s (u.drop k) [] [] [] [] []) (2*k+1) := by
  induction k generalizing u with
  | zero => exact Cost.stop rfl
  | succ k ih =>
    rw [← List.drop_tail,show ones (k+1) = true::ones k by simp [ones,List.replicate_succ]]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih u.tail)).le (by omega)
    apply Cost.step; funext j; cases j <;> rfl

private def inspect (p : Option Bool → Bool) : C :=
  build true ;; seek ;;
  .step (fun h => op .keep .keep (.push (p (h src))) .keep .keep .keep) ;;
  ReadField.discard ;; ReadField.emit

private theorem inspectWords (a : PT x w) (b : PN x n) (p : Option Bool → Bool) :
    PB x (fun i => p ((w i)[n i]?)) := by
  apply (PT.append b a).trans
  apply compileWord (inspect p) 10 1
  intro i
  let u := (w i).drop (n i)
  let d := p u.head?
  have h : Cost (.step (fun h => op .keep .keep (.push (p (h src))) .keep .keep .keep))
      (s u [] [] [] [] []) (s u [] [d] [] [] []) 1 := by
    apply Cost.step; funext j; cases j <;> rfl
  have g : Cost ReadField.emit (s [] [] [d] [] [] []) (s [d] [] [d] [] [] []) 1 := by
    apply Cost.step; funext j; cases j <;> rfl
  have r := (readSize (n i) (w i)).seq ((seek_ok (n i) (w i)).seq
    (h.seq ((ReadField.discard_ok u [] [d] []).seq g)))
  refine ⟨_,r.le (by simp [budget,unary,u]; omega),?_⟩
  change [p ((w i).drop (n i)).head?] = _
  rw [List.head?_drop]

private theorem at_end (a b : ℕ) :
    decide ((unary b)[a]? = some false) = decide (a = b) := by
  simp only [unary,List.getElem?_append,List.length_replicate,List.getElem?_replicate,
    List.getElem?_singleton]
  split_ifs <;> simp_all <;> omega


private def copies : C := .loop (bit src) (.step (fun _ =>
  op .pop (.push true) .keep .keep (.push true) .keep))
private def resetCount : C := .loop (live count) (.step (fun _ =>
  op (.push true) .keep .keep .keep .pop .keep))
private def repeatBlock : C := .loop (live len)
  (copies ;; resetCount ;; .step (fun _ => op .keep .keep .keep .keep .keep .pop))

private theorem copies_ok (n : ℕ) (u d l : Word) :
    Cost copies (s (unary n) u [] [] d l)
      (s [false] (ones n ++ u) [] [] (ones n ++ d) l) (2*n+1) := by
  induction n generalizing u d with
  | zero => exact Cost.stop rfl
  | succ n ih =>
    rw [unarySucc]
    simp only [ones,List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih (true::u) (true::d))).le (by omega)
    apply Cost.step; funext j; cases j <;> rfl

private theorem resetCount_ok (n : ℕ) (u y l : Word) :
    Cost resetCount (s u y [] [] (ones n) l) (s (ones n ++ u) y [] [] [] l) (2*n+1) := by
  induction n generalizing u with
  | zero => exact Cost.stop rfl
  | succ n ih =>
    rw [show ones (n+1) ++ u = ones n ++ true::u by
      simp [ones,List.replicate_add,List.append_assoc],
      show ones (n+1) = true::ones n by simp [ones,List.replicate_succ]]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih (true::u))).le (by omega)
    apply Cost.step; funext j; cases j <;> rfl

private theorem repeat_ok (m n : ℕ) (u : Word) :
    Cost repeatBlock (s (unary n) u [] [] [] (ones m))
      (s (unary n) (ones (m*n) ++ u) [] [] [] []) (m*(4*n+4)+1) := by
  induction m generalizing u with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact Cost.stop rfl
  | succ m ih =>
    rw [show ones (m+1) = true::ones m by simp [ones,List.replicate_succ],
      Nat.succ_mul,show ones (m*n+n) ++ u = ones (m*n) ++ (ones n ++ u) by
        simp only [ones,List.replicate_add,List.append_assoc]]
    have h := copies_ok n u [] (true::ones m)
    rw [List.append_nil] at h
    have r := resetCount_ok n [false] (ones n ++ u) (true::ones m)
    refine (Cost.more (by rfl) (h.seq (r.seq (l:=1) ?_)) (ih (ones n ++ u))).le ?_
    · apply Cost.step; funext j; cases j <;> rfl
    · rw [Nat.succ_mul m (4*n+4)]; omega

private def multiply : C := build true ;; repeatBlock ;; build false ;;
  .step (fun _ => op (.push false) .keep .keep .keep .keep .keep) ;; ReadField.restore

private theorem mult_ok (m n : ℕ) :
    Cost multiply (s (unary m ++ unary n) [] [] [] [] []) (s (unary (m*n)) [] [] [] [] [])
      (budget 12 2 (unary m ++ unary n).length) := by
  have rep := repeat_ok m n []
  rw [List.append_nil] at rep
  have rm := build_ok [] (ones (m*n)) [] [] [] [] n false
  simp only [List.append_nil,Bool.false_eq_true,if_false] at rm
  have fin := ReadField.restore_ok [false] (ones (m*n)) [] []
  simp only [ones,List.reverse_replicate,List.length_replicate] at fin
  refine ((readSize m (unary n)).seq (rep.seq (rm.seq (Cost.seq (k:=1) ?_ fin)))).le ?_
  · apply Cost.step; funext j; cases j <;> rfl
  · simp only [budget,unary,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
    nlinarith [Nat.zero_le (m*n)]

end UnaryOps

open UnaryOps

theorem PN.add (a : PN x m) (b : PN x n) : PN x (fun i => m i + n i) :=
  addWords a b

theorem PN.mul (a : PN x m) (b : PN x n) : PN x (fun i => m i * n i) := by
  apply (PT.append a b).trans
  exact compileWord multiply 12 2 (fun i => ⟨_,mult_ok (m i) (n i),rfl⟩)

theorem PN.eq (a : PN x m) (b : PN x n) : PB x (fun i => decide (m i = n i)) := by
  have h := inspectWords b a (fun z => decide (z = some false))
  simpa only [at_end] using h

theorem PT.getBit (a : PT x w) (b : PN x n) :
    PB x (fun i => (w i)[n i]?.getD false) :=
  inspectWords a b (fun z => z.getD false)

theorem PT.natTail (h : PT x (fun i => unary (n i) ++ w i)) : PT x w := by
  apply h.trans
  apply compileWord (build false) 2 1
  intro i
  have r := build_ok (w i) [] [] [] [] [] (n i) false
  exact ⟨_,r.le (by simp [budget,unary]; omega),rfl⟩

theorem PT.natHead (h : PT x (fun i => unary (n i) ++ w i)) : PN x n := by
  apply h.trans
  obtain ⟨p,hp,e⟩ := compilePartial (.inl ()) (.seq (Attach.scan ())
    (.seq (Attach.drain ()) (Attach.restore ()))) 6 1
  refine ⟨p,hp,fun i => ?_⟩
  let t := init () []
  have a := Attach.scan_ok () t (w i) [] [] (n i)
  simp only [List.append_nil] at a
  have b := Attach.drain_ok () t (w i) (unary (n i)).reverse (unary (n i)).reverse
  have c := Attach.restore_ok () t [] ((w i).reverse ++ (unary (n i)).reverse) (unary (n i)).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have run := Runs.seq a (.seq b c)
  rw [← Attach.init_bank () []] at run
  rw [e _ _ _ run (by simp [budget,unary]; omega)]
  rfl

end Equilibrium.Complexity
