import Equilibrium.StackClock
import Equilibrium.ReadWords

/-! Indexed access to a signed rational field on the binary stack machine.
The input is unary k, a negation flag, then the concatenated canonical
fields. Only the sign bit may change. The most significant numerator bit
distinguishes zero so that negation cannot introduce a negative zero. -/
namespace Equilibrium.Complexity.ReadField
open Stack Reader Reader.R

def encoded (l : List ℚ) := (l.map field).flatten
def input (l : List ℚ) (k : ℕ) (neg : Bool) := unary k ++ neg :: encoded l
def num (q : ℚ) := delimit (digits q.num.natAbs)
def den (q : ℚ) := delimit (digits q.den)
def sign (q : ℚ) := decide (q.num < 0)

theorem parts (q : ℚ) : field q = sign q :: (num q ++ den q) := rfl

theorem leading (q : ℚ) : (num q).reverse.head? = some (decide (q.num ≠ 0)) := by
  have hn : digits q.num.natAbs ≠ [] := by simp [digits]
  rw [List.head?_reverse,num,delimit,List.getLast?_append_of_ne_nil _ hn,
    List.getLast?_eq_getLast hn]
  unfold digits
  rw [List.getLast_ofFn]
  change some (q.num.natAbs.testBit q.num.natAbs.log2) = _
  by_cases z : q.num = 0
  · simp [z,Nat.testBit_to_div_mod]
  have e : q.num.natAbs / 2^q.num.natAbs.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using Nat.log2_self_le (Int.natAbs_ne_zero.mpr z)
    · simpa [pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=q.num.natAbs)
  rw [Nat.testBit_to_div_mod,e,decide_eq_true z]
  rfl

def flip (b signBit nz : Bool) := (b != signBit) && nz

theorem flipped (q : ℚ) (b : Bool) :
    field (if b then -q else q) =
      flip b (sign q) (decide (q.num ≠ 0)) :: (num q ++ den q) := by
  have hs : flip b (sign q) (decide (q.num ≠ 0)) = sign (if b then -q else q) := by
    rcases lt_trichotomy q.num 0 with h|h|h
    · have h' : ¬ -q.num < 0 := by omega
      cases b <;> simp only [sign,flip,Bool.false_eq_true,if_false,if_true,Rat.neg_num,
        decide_eq_true h,decide_eq_true h.ne,decide_eq_false h'] <;> rfl
    · cases b <;> simp [sign,flip,Rat.neg_num,h]
    · have h' : -q.num < 0 := by omega
      cases b <;> simp only [sign,flip,Bool.false_eq_true,if_false,if_true,Rat.neg_num,
        decide_eq_false (not_lt.mpr h.le),decide_eq_true h.ne',decide_eq_true h'] <;> rfl
  rw [parts,hs]
  cases b <;> simp [num,den,Rat.neg_num,Rat.neg_den]

variable (x y z u d : Word)

def index : C :=
  .loop (bit src) (.step fun _ => op .pop .keep .keep .keep (.push true) .keep) ;;
  pop ;; .step (fun h => op .pop .keep (.push (bit src h)) .keep .keep .keep)

theorem index_ok (k : ℕ) (b : Bool) :
    Cost index (s (unary k ++ b::x) [] [] [] [] []) (s x [] [b] [] (ones k) []) (2*k+3) := by
  have loop (k : ℕ) (d : Word) :
      Cost (.loop (bit src) (.step fun _ => op .pop .keep .keep .keep (.push true) .keep))
        (s (unary k ++ b::x) [] [] [] d []) (s (false::b::x) [] [] [] (ones k ++ d) [])
        (2*k+1) := by
    induction k generalizing d with
    | zero => exact Cost.stop rfl
    | succ k ih =>
      rw [unarySucc,List.cons_append]
      simp only [ones,List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
      refine (Cost.more (by rfl) (k:=1) ?_ (ih (true::d))).le (by omega)
      apply Cost.step; funext i; cases i <;> rfl
  have h := loop k []
  rw [List.append_nil] at h
  refine (h.seq (Cost.seq (l:=1) (pop_ok _ _ _ _ _ _ _) ?_)).le (by omega)
  apply Cost.step; funext i; cases i <;> rfl

def skip : C := .loop (live count) (cnt ;; pop ;; grab false ;; grab false)

theorem skip_ok (l : List ℚ) :
    Cost skip (s (encoded l ++ x) [] z [] (ones l.length) []) (s x [] z [] [] [])
      (3*l.length+4*(encoded l).length+1) := by
  induction l with
  | nil => exact Cost.stop rfl
  | cons q l ih =>
    have e : encoded (q::l) = sign q :: (num q ++ den q ++ encoded l) := by
      simp [encoded,parts]
    rw [e,List.cons_append,List.append_assoc,List.append_assoc,List.length_cons]
    have hn := grab_ok (den q ++ (encoded l ++ x)) [] z [] (ones l.length)
      (digits q.num.natAbs) false
    have hd := grab_ok (encoded l ++ x) [] z [] (ones l.length) (digits q.den) false
    rw [show ones (l.length+1) = true::ones l.length by simp [ones,List.replicate_succ]]
    refine (Cost.more (by rfl) ((cnt_ok _ _ _ _ _ _ _).seq
      ((pop_ok _ _ _ _ _ _ _).seq (hn.seq hd))) ih).le ?_
    simp only [List.length_cons,List.length_append,num,den]
    omega

def copy : C :=
  .loop (bit src) (.step fun _ => op .pop (.push true) .keep .keep .keep (.push true)) ;;
  .step (fun _ => op .pop (.push false) .keep .keep .keep .keep) ;;
  .loop (live len) (pull true)

theorem copy_ok (a : Word) :
    Cost copy (s (delimit a ++ x) y z u [] []) (s x ((delimit a).reverse ++ y) z u [] [])
      (2*(delimit a).length+1) := by
  have loop (n : ℕ) (y d : Word) :
      Cost (.loop (bit src) (.step fun _ => op .pop (.push true) .keep .keep .keep (.push true)))
        (s (unary n ++ (a++x)) y z u [] d)
        (s (false::(a++x)) (ones n ++ y) z u [] (ones n ++ d)) (2*n+1) := by
    induction n generalizing y d with
    | zero => exact Cost.stop rfl
    | succ n ih =>
      rw [unarySucc,List.cons_append]
      simp only [ones,List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
      refine (Cost.more (by rfl) (k:=1) ?_ (ih (true::y) (true::d))).le (by omega)
      apply Cost.step; funext i; cases i <;> rfl
  have h := loop a.length y []
  rw [List.append_nil] at h
  have p := pull_ok x (false::(ones a.length ++ y)) z u [] a true
  simp only [save,if_true] at p
  have e : (delimit a).reverse ++ y = a.reverse ++ false::(ones a.length ++ y) := by
    simp [delimit,unary,ones,List.append_assoc]
  rw [e,delimit,List.append_assoc]
  refine (h.seq (Cost.seq (k:=1) ?_ p)).le (by simp [unary]; omega)
  apply Cost.step; funext i; cases i <;> rfl


def discard : C := .loop (live src) pop
def restore : C := .loop (live out) (.step (fun h =>
    op (.push (bit out h)) .pop .keep .keep .keep .keep))

theorem discard_ok : Cost discard (s x y z u [] []) (s [] y z u [] []) (2*x.length+1) := by
  induction x with
  | nil => exact Cost.stop rfl
  | cons a x ih =>
    rw [List.length_cons]
    exact (Cost.more (by rfl) (pop_ok _ _ _ _ _ _ _) ih).le (by omega)

theorem restore_ok : Cost restore (s x y z u [] [])
    (s (y.reverse ++ x) [] z u [] []) (2*y.length+1) := by
  induction y generalizing x with
  | nil => exact Cost.stop rfl
  | cons a y ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih (a::x))).le (by omega)
    apply Cost.step; funext i; cases i <;> rfl

def remember : C := .step fun h => op .pop .keep .keep (.push (bit src h)) .keep .keep
def update : C := .step fun h => op .keep .keep
    (.push (flip (bit formTape h) (bit back h) (bit out h))) .keep .keep .keep
def emit : C := .step fun h => op (.push (bit formTape h)) .keep .keep .keep .keep .keep
def extract : C := remember ;; copy ;; update ;; copy ;; discard ;; restore ;; emit

theorem extract_ok (q : ℚ) (b : Bool) :
    let f := flip b (sign q) (decide (q.num ≠ 0))
    Cost extract (s (field q ++ x) [] [b] [] [] [])
      (s (field (if b then -q else q)) [] [f,b] [sign q] [] [])
      (4*(field q).length + 2*x.length + 7) := by
  intro f
  have ha := copy_ok (den q ++ x) [] [b] [sign q] (digits q.num.natAbs)
  change Cost copy (s (num q ++ (den q ++ x)) [] [b] [sign q] [] [])
    (s (den q ++ x) ((num q).reverse ++ []) [b] [sign q] [] []) (2*(num q).length+1) at ha
  rw [List.append_nil] at ha
  have hb : Cost update (s (den q ++ x) (num q).reverse [b] [sign q] [] [])
      (s (den q ++ x) (num q).reverse [f,b] [sign q] [] []) 1 := by
    apply Cost.step
    funext j
    cases j <;> first | rfl | simp [act,op,s,slots,tops,bit,leading,Op.act,f,-List.head?_reverse]
  have hc := copy_ok x (num q).reverse [f,b] [sign q] (digits q.den)
  change Cost copy (s (den q ++ x) (num q).reverse [f,b] [sign q] [] [])
    (s x ((den q).reverse ++ (num q).reverse) [f,b] [sign q] [] []) (2*(den q).length+1) at hc
  rw [← List.reverse_append] at hc
  have hd := restore_ok [] (num q ++ den q).reverse [f,b] [sign q]
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hd
  rw [flipped,parts,List.cons_append,List.append_assoc]
  refine (Cost.seq (k:=1) ?_ (ha.seq (hb.seq (hc.seq ((discard_ok _ _ _ _).seq
    (Cost.seq (l:=1) hd ?_)))))).le ?_
  · apply Cost.step; funext i; cases i <;> rfl
  · apply Cost.step; funext i; cases i <;> rfl
  · simp only [List.length_cons,List.length_append]; omega

def command := index ;; skip ;; extract

theorem run_split (l r : List ℚ) (q : ℚ) (b : Bool) :
    let w := input (l ++ q::r) l.length b
    ∃ t n, Runs command (init src w) t n ∧ n ≤ budget 10 1 w.length ∧
      t src = field (if b then -q else q) := by
  intro w
  have e : encoded (l ++ q::r) = encoded l ++ (field q ++ encoded r) := by simp [encoded]
  have ha := index_ok (encoded (l ++ q::r)) l.length b
  rw [e] at ha
  have hb := skip_ok (field q ++ encoded r) [b] l
  obtain ⟨n,run,cost⟩ := ha.seq (hb.seq (extract_ok (encoded r) q b))
  have start : init src w =
      s (unary l.length ++ b::(encoded l ++ (field q ++ encoded r))) [] [] [] [] [] := by
    unfold w input
    rw [e]
    funext j; cases j <;> rfl
  rw [start]
  refine ⟨_,_,run,cost.trans ?_,rfl⟩
  unfold w input budget
  rw [e]
  simp only [unary,List.length_append,List.length_cons,List.length_replicate,List.length_nil,pow_one]
  omega

theorem run (l : List ℚ) (k : ℕ) (b : Bool) (hk : k < l.length) :
    let w := input l k b
    ∃ t n, Runs command (init src w) t n ∧ n ≤ budget 10 1 w.length ∧
      t src = field (if b then -l[k] else l[k]) := by
  have e := List.take_append_drop k l
  rw [List.drop_eq_getElem_cons hk] at e
  have r := run_split (l.take k) (l.drop (k+1)) l[k] b
  rw [e,List.length_take_of_le hk.le] at r
  exact r

theorem polynomial :
    ∃ f, Poly f ∧ ∀ (l : List ℚ) (k : ℕ) (b : Bool) (hk : k < l.length),
      f (input l k b) = field (if b then -l[k] else l[k]) := by
  obtain ⟨f,hf,out⟩ := compilePartial src command 10 1
  refine ⟨f,hf,?_⟩
  intro l k b hk
  obtain ⟨t,n,trace,cost,eq⟩ := run l k b hk
  exact (out _ t n trace cost).trans eq

end Equilibrium.Complexity.ReadField
