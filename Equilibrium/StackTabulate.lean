import Equilibrium.StackNormal
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Notation

/-!
# Tabulating polynomial-time commands

The input contains a unary count n and a payload w. A subroutine reads
pair w (unary j) for j from n-1 down to zero. Each answer is prepended
to the output, so the resulting blocks are in increasing order. Arbitrary
subroutine scratch tapes are emptied after each invocation.
-/
namespace Equilibrium.Complexity.Stack.Tabulate
open scoped Classical
variable {I : Type} [DecidableEq I] (i : I)

abbrev Tape (I : Type) := I ⊕ Fin 5

/-- Count, reversed payload, temporary stack, accumulated output, length. -/
def side (k w t o l : Word) : Bank (Fin 5) := ![k,w,t,o,l]
def box (x k w t o l : Word) : Bank (Tape I) :=
  Sum.elim (init i x) (side k w t o l)

def ops (x k w t o l : Op) : Tape I → Op :=
  Sum.elim (fun h => if h = i then x else .keep) ![k,w,t,o,l]

def live (j : Tape I) (h : Heads (Tape I)) := (h j).isSome
def move (j : Tape I) (f : Bool → Tape I → Op) : Cmd (Tape I) :=
  .loop (live j) (.step (fun h => f ((h j).getD false)))

private theorem press (x k w t o l : Word) (a b c d e f : Op) :
    Runs (.step (fun _ => ops i a b c d e f)) (box i x k w t o l)
      (box i (a.act x) (b.act k) (c.act w) (d.act t) (e.act o) (f.act l)) 1 := by
  have eq : act (fun _ => ops i a b c d e f) (box i x k w t o l) =
      box i (a.act x) (b.act k) (c.act w) (d.act t) (e.act o) (f.act l) := by
    funext j
    rcases j with j|j
    · by_cases h : j = i <;> simp [box,ops,act,init,h,Op.act]
    · fin_cases j <;> rfl
  rw [← eq]
  exact .step _ _

private theorem shove (j : Tape I) (f : Bool → Tape I → Op)
    {x k w t o l : Word} {b : Bool} (head : (box i x k w t o l j).head? = some b)
    {a c d e m n : Op} (eq : f b = ops i a c d e m n) :
    Runs (.step (fun h => f ((h j).getD false))) (box i x k w t o l)
      (box i (a.act x) (c.act k) (d.act w) (e.act t) (m.act o) (n.act l)) 1 := by
  have h := Runs.step (fun h : Heads (Tape I) => f ((h j).getD false)) (box i x k w t o l)
  have he : act (fun h : Heads (Tape I) => f ((h j).getD false)) (box i x k w t o l) =
      box i (a.act x) (c.act k) (d.act w) (e.act t) (m.act o) (n.act l) := by
    funext p
    simp only [act,tops,head,Option.getD_some,eq]
    rcases p with p|p
    · by_cases hp : p = i <;> simp [box,ops,init,hp,Op.act]
    · fin_cases p <;> rfl
  rwa [he] at h

private def stash := move (.inl i) (fun b => ops i .pop .keep (.push b) .keep .keep .keep)
private theorem stash_runs (x k w t o l : Word) :
    Runs (stash i) (box i x k w t o l)
      (box i [] k (x.reverse ++ w) t o l) (2*x.length+1) := by
  induction x generalizing w with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop (by simp [live,tops,box,init])
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    refine .more (by simp [live,tops,box,init]) ?_ (ih (b::w))
    exact shove i (.inl i) (fun b => ops i .pop .keep (.push b) .keep .keep .keep)
      (b := b) (a := .pop) (c := .keep) (d := (.push b)) (e := .keep) (m := .keep) (n := .keep) (by simp [box,init]) rfl

private def payload := move (.inr 1) (fun b => ops i (.push b) .keep .pop (.push b) .keep (.push true))
private theorem payload_runs (x k w t o l : Word) :
    Runs (payload i) (box i x k w t o l)
      (box i (w.reverse ++ x) k [] (w.reverse ++ t) o (List.replicate w.length true ++ l)) (2*w.length+1) := by
  induction w generalizing x t l with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,List.replicate_zero]
    exact .stop rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(w.length+1)+1 = 1+1+(2*w.length+1) by omega]
    rw [List.append_assoc,List.singleton_append]
    rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    refine .more rfl ?_ (ih (b::x) (b::t) (true::l))
    exact shove i (.inr 1) (fun b => ops i (.push b) .keep .pop (.push b) .keep (.push true))
      (b := b) (a := (.push b)) (c := .keep) (d := .pop) (e := (.push b)) (m := .keep) (n := (.push true)) rfl rfl

private def index := move (.inr 0) (fun b => ops i (.push b) .pop .keep (.push b) .keep .keep)
private theorem index_runs (x k w t o l : Word) :
    Runs (index i) (box i x k w t o l)
      (box i (k.reverse ++ x) [] w (k.reverse ++ t) o l) (2*k.length+1) := by
  induction k generalizing x t with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b k ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(k.length+1)+1 = 1+1+(2*k.length+1) by omega]
    rw [List.append_assoc,List.singleton_append]
    refine .more rfl ?_ (ih (b::x) (b::t))
    exact shove i (.inr 0) (fun b => ops i (.push b) .pop .keep (.push b) .keep .keep)
      (b := b) (a := (.push b)) (c := .pop) (d := .keep) (e := (.push b)) (m := .keep) (n := .keep) rfl rfl

private def reset := move (.inr 2) (fun b => ops i .keep (.push b) .keep .pop .keep .keep)
private theorem reset_runs (x k w t o l : Word) :
    Runs (reset i) (box i x k w t o l)
      (box i x (t.reverse ++ k) w [] o l) (2*t.length+1) := by
  induction t generalizing k with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(t.length+1)+1 = 1+1+(2*t.length+1) by omega]
    refine .more rfl ?_ (ih (b::k))
    exact shove i (.inr 2) (fun b => ops i .keep (.push b) .keep .pop .keep .keep)
      (b := b) (a := .keep) (c := (.push b)) (d := .keep) (e := .pop) (m := .keep) (n := .keep) rfl rfl

private def back := move (.inr 2) (fun b => ops i .keep .keep (.push b) .pop .keep .keep)
private theorem back_runs (x k w t o l : Word) :
    Runs (back i) (box i x k w t o l)
      (box i x k (t.reverse ++ w) [] o l) (2*t.length+1) := by
  induction t generalizing w with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(t.length+1)+1 = 1+1+(2*t.length+1) by omega]
    refine .more rfl ?_ (ih (b::w))
    exact shove i (.inr 2) (fun b => ops i .keep .keep (.push b) .pop .keep .keep)
      (b := b) (a := .keep) (c := .keep) (d := (.push b)) (e := .pop) (m := .keep) (n := .keep) rfl rfl

private def len := move (.inr 4) (fun b => ops i (.push b) .keep .keep .keep .keep .pop)
private theorem len_runs (x k w t o l : Word) :
    Runs (len i) (box i x k w t o l)
      (box i (l.reverse ++ x) k w t o []) (2*l.length+1) := by
  induction l generalizing x with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(l.length+1)+1 = 1+1+(2*l.length+1) by omega]
    refine .more rfl ?_ (ih (b::x))
    exact shove i (.inr 4) (fun b => ops i (.push b) .keep .keep .keep .keep .pop)
      (b := b) (a := (.push b)) (c := .keep) (d := .keep) (e := .keep) (m := .keep) (n := .pop) rfl rfl

private def store := move (.inr 2) (fun b => ops i .keep .keep .keep .pop (.push b) .keep)
private theorem store_runs (x k w t o l : Word) :
    Runs (store i) (box i x k w t o l)
      (box i x k w [] (t.reverse ++ o) l) (2*t.length+1) := by
  induction t generalizing o with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(t.length+1)+1 = 1+1+(2*t.length+1) by omega]
    refine .more rfl ?_ (ih (b::o))
    exact shove i (.inr 2) (fun b => ops i .keep .keep .keep .pop (.push b) .keep)
      (b := b) (a := .keep) (c := .keep) (d := .keep) (e := .pop) (m := (.push b)) (n := .keep) rfl rfl

private def retr := move (.inr 3) (fun b => ops i .keep .keep .keep (.push b) .pop .keep)
private theorem retr_runs (x k w t o l : Word) :
    Runs (retr i) (box i x k w t o l)
      (box i x k w (o.reverse ++ t) [] l) (2*o.length+1) := by
  induction o generalizing t with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b o ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(o.length+1)+1 = 1+1+(2*o.length+1) by omega]
    refine .more rfl ?_ (ih (b::t))
    exact shove i (.inr 3) (fun b => ops i .keep .keep .keep (.push b) .pop .keep)
      (b := b) (a := .keep) (c := .keep) (d := .keep) (e := (.push b)) (m := .pop) (n := .keep) rfl rfl

private def deliver := move (.inr 2) (fun b => ops i (.push b) .keep .keep .pop .keep .keep)
private theorem deliver_runs (x k w t o l : Word) :
    Runs (deliver i) (box i x k w t o l)
      (box i (t.reverse ++ x) k w [] o l) (2*t.length+1) := by
  induction t generalizing x with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero]
    exact .stop rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(t.length+1)+1 = 1+1+(2*t.length+1) by omega]
    refine .more rfl ?_ (ih (b::x))
    exact shove i (.inr 2) (fun b => ops i (.push b) .keep .keep .pop .keep .keep)
      (b := b) (a := (.push b)) (c := .keep) (d := .keep) (e := .pop) (m := .keep) (n := .keep) rfl rfl


private def parse (save : Bool) : Cmd (Tape I) :=
  .seq (.loop (fun h => (h (.inl i)).getD false)
    (.step (fun _ => ops i .pop (if save then .push true else .keep) .keep .keep .keep .keep)))
    (.step (fun _ => ops i .pop .keep .keep .keep .keep .keep))

private theorem parse_runs (save : Bool) (x k : Word) (n : ℕ) :
    Runs (parse i save) (box i (unary n ++ x) k [] [] [] [])
      (box i x (if save then List.replicate n true ++ k else k) [] [] [] []) (2*n+2) := by
  let op := if save then Op.push true else Op.keep
  have h (n : ℕ) (k : Word) :
      Runs (.loop (fun h => (h (.inl i)).getD false)
        (.step (fun _ => ops i .pop op .keep .keep .keep .keep)))
        (box i (unary n ++ x) k [] [] [] [])
        (box i (false::x) (if save then List.replicate n true ++ k else k) [] [] [] []) (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.mul_zero,List.replicate_zero,List.nil_append,ite_self]
      exact .stop (by simp [tops,box,init,unary])
    | succ n ih =>
      rw [show unary (n+1) = true :: unary n by simp [unary,List.replicate_succ],
        List.cons_append,show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
      have e := ih (op.act k)
      rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
      have eq : (if save then List.replicate n true ++ op.act k else op.act k) =
          (if save then List.replicate n true ++ true::k else k) := by
        cases save <;> rfl
      rw [eq] at e
      exact .more (by simp [tops,box,init])
        (press i (true :: (unary n ++ x)) k [] [] [] [] .pop op .keep .keep .keep .keep) e
  rw [show 2*n+2 = (2*n+1)+1 by omega]
  exact .seq (h n k) (press i (false::x) _ [] [] [] [] .pop .keep .keep .keep .keep .keep)

private def beginTable := Cmd.seq (parse i false) (.seq (parse i true) (stash i))

private def frame (n : ℕ) (w o : Word) :=
  box i [] (List.replicate n true) w.reverse [] o []

private theorem begin_runs (n : ℕ) (w : Word) :
    Runs (beginTable i) (init (.inl i) (pair (unary n) w)) (frame i n w [])
      ((2*(unary n).length+2)+((2*n+2)+(2*w.length+1))) := by
  have init_box (x : Word) : init (Sum.inl i : Tape I) x = box i x [] [] [] [] [] := by
    funext j
    rcases j with j|j
    · simp [box,init]
    · fin_cases j <;> rfl
  have u := parse_runs i true w [] n
  have s := stash_runs i w (List.replicate n true) [] [] [] []
  simp only [if_true,List.append_nil] at u s
  rw [init_box,pair,List.append_assoc]
  exact .seq (parse_runs i false _ _ _) (.seq u s)


private def argument := Cmd.seq
  (.step (fun _ => ops i (.push false) .pop .keep .keep .keep .keep))
  (.seq (index i) (.seq (reset i) (.seq (payload i) (.seq (back i)
    (.seq (.step (fun _ => ops i (.push false) .keep .keep .keep .keep .keep)) (len i))))))

private theorem argument_runs (j : ℕ) (w o : Word) :
    Runs (argument i) (frame i (j+1) w o)
      (box i (pair w (unary j)) (List.replicate j true) w.reverse [] o [])
      (4*j + 6*w.length + 7) := by
  let k := List.replicate j true
  let l := List.replicate w.length true
  have a := index_runs i [false] k w.reverse [] o []
  have b := reset_runs i (unary j) [] w.reverse k o []
  have c := payload_runs i (unary j) k w.reverse [] o []
  have d := back_runs i (w ++ unary j) k [] w o l
  have e := len_runs i (false::(w ++ unary j)) k w.reverse [] o l
  simp only [k,l,List.reverse_replicate,List.length_replicate,List.reverse_reverse,
    List.length_reverse,List.append_nil] at a b c d e
  have r := Runs.seq (press i [] (true::k) w.reverse [] o []
    (.push false) .pop .keep .keep .keep .keep)
    (.seq a (.seq b (.seq c (.seq d (.seq
      (press i (w ++ unary j) k w.reverse [] o l (.push false) .keep .keep .keep .keep .keep) e)))))
  rw [show 4*j + 6*w.length + 7 =
    1+((2*j+1)+((2*j+1)+((2*w.length+1)+((2*w.length+1)+(1+(2*w.length+1)))))) by omega]
  unfold frame pair
  rw [List.replicate_succ,unary,List.append_assoc,List.append_assoc,List.singleton_append]
  exact r

private def popAll (h : Heads (Tape I)) : Tape I → Op :=
  Sum.elim (fun _ => .pop) (fun j => if j = 2 then
    match h (.inl i) with
    | none => .keep
    | some b => .push b
    else .keep)

variable [Fintype I]
private def erase : Cmd (Tape I) :=
  .loop (fun h => decide (∃ j, (h (.inl j)).isSome = true)) (.step (popAll i))

private def filled (x : Bank I) (k w t o : Word) :=
  Sum.elim x (side k w t o [])

private theorem erase_runs (x : Bank I) (k w t o : Word) (N : ℕ)
    (bound : ∀ j, (x j).length ≤ N) :
    ∃ r, Runs (erase i) (filled x k w t o)
      (box i [] k w ((x i).reverse ++ t) o []) r ∧ r ≤ 2*N+1 := by
  induction N using Nat.strong_induction_on generalizing x t with
  | h N ih =>
    by_cases h : ∃ j, (x j).head?.isSome = true
    · have hp : 0 < N := by
        obtain ⟨j,hj⟩ := h
        have hn := bound j
        cases e : x j <;> simp [e] at hn hj
        omega
      let y : Bank I := fun j => (x j).tail
      let t' := match (x i).head? with
        | none => t
        | some b => b::t
      have e : act (popAll i) (filled x k w t o) = filled y k w t' o := by
        funext j
        rcases j with j|j
        · rfl
        · fin_cases j <;> first | rfl | cases he : (x i).head? <;>
            simp [popAll,act,filled,tops,t',side,Op.act,he]
      have g := Runs.step (popAll i) (filled x k w t o)
      rw [e] at g
      have le (j) : (y j).length ≤ N-1 := by
        simp only [y,List.length_tail]
        exact Nat.sub_le_sub_right (bound j) _
      obtain ⟨r,rr,hr⟩ := ih (N-1) (by omega) y t' le
      have eq : (y i).reverse ++ t' = (x i).reverse ++ t := by
        unfold y t'
        cases (x i) <;> simp
      rw [eq] at rr
      exact ⟨_,.more (decide_eq_true h) g rr,by omega⟩
    · have z (j) : x j = [] := by
        cases e : x j with
        | nil => rfl
        | cons a u => exact (h ⟨j,by simp [e]⟩).elim
      have eq : box i [] k w ((x i).reverse ++ t) o [] = filled x k w t o := by
        simp only [z,List.reverse_nil,List.nil_append]
        have e : init i [] = x := by funext j; simp [init,z]
        simp only [box,filled,e]
      rw [eq]
      exact ⟨1,.stop (decide_eq_false h),by omega⟩

private def body (c : Cmd I) := Cmd.seq (argument i)
  (.seq (extend (Fin 5) c) (.seq (erase i) (store i)))

private theorem body_runs (w o : Word) (j : ℕ) {c : Cmd I} {x : Bank I} {n : ℕ}
    (h : Runs c (init i (pair w (unary j))) x n) :
    ∃ r, Runs (body i c) (frame i (j+1) w o) (frame i j w (x i ++ o)) r ∧
      r ≤ 10*j + 16*w.length + 5*n + 20 := by
  let k := List.replicate j true
  let N := (pair w (unary j)).length + n
  have bound (p : I) : (x p).length ≤ N := by
    refine (h.length_bound p).trans ?_
    unfold init N
    split <;> simp
  have mid := h.extend_right (side k w.reverse [] o [])
  obtain ⟨d,r,hd⟩ := erase_runs i x k w.reverse [] o N bound
  have endrun := store_runs i [] k w.reverse (x i).reverse o []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at r endrun
  refine ⟨_,.seq (argument_runs i j w o) (.seq mid (.seq r endrun)),?_⟩
  have hf := bound i
  simp only [N,pair,unary,List.length_append,List.length_replicate,List.length_singleton] at hd hf
  omega


private def rows (c : Cmd I) := Cmd.loop (live (.inr 0)) (body i c)

private theorem rows_runs (c : Cmd I) (w : Word) (K n : ℕ) (f : Fin n → Word)
    (h : ∀ j o, ∃ d, Runs (body i c) (frame i (j.val+1) w o)
      (frame i j.val w (f j ++ o)) d ∧ 1+d ≤ K) (o : Word) :
    ∃ r, Runs (rows i c) (frame i n w o) (frame i 0 w ((List.ofFn f).flatten ++ o)) r ∧
      r ≤ n*K + 1 := by
  induction n generalizing o with
  | zero =>
    simp only [List.ofFn_zero,List.flatten_nil,List.nil_append,Nat.zero_mul]
    exact ⟨1,.stop rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,le⟩ := h (Fin.last n) o
    obtain ⟨r,hr,ub⟩ := ih (fun j => f j.castSucc) (fun j => h j.castSucc) (f (Fin.last n) ++ o)
    rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.append_assoc]
    refine ⟨_,.more ?_ hd hr,?_⟩
    · simp [live,tops,frame,box,side,List.replicate_succ]
    · rw [Nat.succ_mul]
      omega

private def finish := Cmd.seq (retr i) (deliver i)

omit [Fintype I] in
private theorem finish_runs (w o : Word) :
    Runs (finish i) (frame i 0 w o)
      (box i o [] w.reverse [] [] []) (4*o.length+2) := by
  have a := retr_runs i [] [] w.reverse [] o []
  have b := deliver_runs i [] [] w.reverse o.reverse [] []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  rw [show 4*o.length+2 = (2*o.length+1)+(2*o.length+1) by omega]
  exact .seq a b

def command (c : Cmd I) := Cmd.seq (beginTable i) (.seq (rows i c) (finish i))

def rowCost (a b : ℕ) := 50 + 5*(a*2^b)
def coefficient (a b : ℕ) := 5 * rowCost a b + 20

private theorem one_bound {n a b d : ℕ} (w : Word) (j : Fin n)
    (h : d ≤ budget a b (pair w (unary j.val)).length) :
    1 + (10*j.val + 16*w.length + 5*d + 20) ≤
      budget (rowCost a b) (b+1) (pair (unary n) w).length := by
  let L := (pair (unary n) w).length
  have ub : (pair w (unary j.val)).length+1 ≤ 2*(L+1) := by
    simp [pair,unary,L]
    omega
  have hh : d ≤ a * 2^b * (L+1)^(b+1) := by
    unfold budget at h
    refine h.trans ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    refine (Nat.pow_le_pow_left ub b).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  have he : L+1 ≤ (L+1)^(b+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < L+1) (by omega : 1 ≤ b+1)
  have e : j.val + w.length ≤ L := by simp [L,pair,unary]; omega
  dsimp only [L] at hh he e
  unfold budget rowCost
  rw [add_mul,mul_assoc 5]
  omega


private theorem total_bound {a b n d L r : ℕ} (size : n ≤ L)
    (start : d ≤ 4*L+4)
    (loops : r ≤ n*budget (rowCost a b) (b+1) L+1)
    {z : ℕ} (endLen : z ≤ r) :
    d+(r+(4*z+2)) ≤ budget (coefficient a b) (b+2) L := by
  have one : L+1 ≤ (L+1)^(b+2) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < L+1) (by omega : 1 ≤ b+2)
  have e : n*budget (rowCost a b) (b+1) L ≤ rowCost a b*(L+1)^(b+2) := by
    rw [budget,pow_succ (L+1) (b+1),← mul_assoc (rowCost a b),mul_comm n]
    exact Nat.mul_le_mul_left _ (by omega : n ≤ L+1)
  rw [budget,coefficient,add_mul,mul_assoc 5]
  omega

/-- Only valid subroutine calls need a termination proof. The result is a
new structured command, so it can also serve as the body of another table. -/
theorem valid_run (c : Cmd I) (a b n : ℕ) (w : Word) (f : Fin n → Word)
    (h : ∀ j : Fin n, ∃ t d, Runs c (init i (pair w (unary j.val))) t d ∧
      d ≤ budget a b (pair w (unary j.val)).length ∧ t i = f j) :
    ∃ t r, Runs (command i c) (init (.inl i) (pair (unary n) w)) t r ∧
      r ≤ budget (coefficient a b) (b+2) (pair (unary n) w).length ∧
      t (.inl i) = (List.ofFn f).flatten := by
  let L := (pair (unary n) w).length
  let K := budget (rowCost a b) (b+1) L
  have step (j : Fin n) (o : Word) : ∃ d, Runs (body i c) (frame i (j.val+1) w o)
      (frame i j.val w (f j ++ o)) d ∧ 1+d ≤ K := by
    obtain ⟨x,n,hx,ub,out⟩ := h j
    obtain ⟨d,r,cost⟩ := body_runs i w o j.val hx
    rw [out] at r
    exact ⟨d,r,(Nat.add_le_add_left cost 1).trans (one_bound w j ub)⟩
  obtain ⟨r,rr,hr⟩ := rows_runs i c w K n f step []
  rw [List.append_nil] at rr
  have len := rr.length_bound (.inr 3)
  change (List.ofFn f).flatten.length ≤ 0+r at len
  rw [zero_add] at len
  refine ⟨_,_,.seq (begin_runs i n w) (.seq rr (finish_runs i w _)),?_,?_⟩
  · refine total_bound (n := n) (L := (pair (unary n) w).length) ?_ ?_ hr len
    · simp [pair,unary]; omega
    · simp [pair,unary]; omega
  · simp [box,init]

/-- Every structured generator can be clocked for use as a total
polynomial-time tabulator on binary words. -/
theorem poly (c : Cmd I) (a b : ℕ) :
    ∃ g, Poly g ∧ ∀ (n : ℕ) (w : Word) (f : Fin n → Word),
      (∀ j : Fin n, ∃ t d, Runs c (init i (pair w (unary j.val))) t d ∧
        d ≤ budget a b (pair w (unary j.val)).length ∧ t i = f j) →
      g (pair (unary n) w) = (List.ofFn f).flatten := by
  obtain ⟨g,hg,out⟩ := compilePartial (.inl i) (command i c) (coefficient a b) (b+2)
  refine ⟨g,hg,fun n w f h => ?_⟩
  obtain ⟨t,r,trace,cost,result⟩ := valid_run i c a b n w f h
  exact (out _ t r trace cost).trans result

end Equilibrium.Complexity.Stack.Tabulate

namespace Equilibrium.Complexity

/-- Polynomial time is closed under concatenation over a unary index range.
The outer input is a pair consisting of the unary count and the payload. -/
theorem Poly.tabulate {f : Word → Word} (hf : Poly f) :
    ∃ g, Poly g ∧ ∀ n w, g (pair (unary n) w) =
      (List.ofFn fun i : Fin n => f (pair w (unary i.val))).flatten := by
  obtain ⟨I,fi,di,i,c,a,b,hc⟩ := Stack.normalize hf
  letI : Fintype I := fi
  letI : DecidableEq I := di
  obtain ⟨g,hg,out⟩ := Stack.Tabulate.poly i c a b
  exact ⟨g,hg,fun n w => out n w (fun j => f (pair w (unary j.val))) (fun _ => hc _)⟩

end Equilibrium.Complexity
