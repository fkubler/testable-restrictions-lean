import Equilibrium.MatrixOrder

/-!
# General preferences. Each matrix field is a signed copy or a constant

The address, sign and operation are independent of every rational input.
Only one bit of the guessed word can affect them. In particular, if the
two utility columns coincide, their contributions cancel syntactically.
-/
namespace Equilibrium.Complexity.MatrixOrder.GeneralEntry
open Certificates
open Fields (Atom Arms Col)
variable {H T S : Type}

inductive Address (H T S : Type)
  | price (t : T) (i : S)
  | supply (t : T) (i : S)
  | income (h : H) (t : T)
  deriving DecidableEq

inductive Instruction (H T S : Type)
  | zero
  | one (neg : Bool)
  | copy (neg : Bool) (a : Address H T S)
  deriving DecidableEq

def Address.read (x : Fields.Data H T S) : Address H T S → ℚ
  | .price t i => x.p t i
  | .supply t i => x.w t i
  | .income h t => x.m h t

def signed (neg : Bool) (q : ℚ) := if neg then -q else q

def Instruction.value (x : Fields.Data H T S) : Instruction H T S → ℚ
  | .zero => 0
  | .one n => signed n 1
  | .copy n a => signed n (a.read x)

/-- The default for a price/weight ratio is unreachable for these rows. -/
def operand (n : Bool) : Atom H T S → Instruction H T S
  | .zero => .zero
  | .one => .one n
  | .price t i => .copy n (.price t i)
  | .supply t i => .copy n (.supply t i)
  | .income h t => .copy n (.income h t)
  | .ratio .. => .zero

def reduce : Arms H T S → Instruction H T S
  | (.zero,b) => operand true b
  | (a,.zero) => operand false a
  | _ => .zero

/-- Syntactic invariant on the two operands. No ratios, and the only
possible pair of nonzero operands is the pair of unit coefficients. -/
def Plain : Atom H T S → Prop
  | .ratio .. => False
  | _ => True

def Allowed (a b : Atom H T S) : Prop :=
  Plain a ∧ Plain b ∧ (a = .zero ∨ b = .zero ∨ (a = .one ∧ b = .one))

theorem Allowed.swap {a b : Atom H T S} (p : Allowed a b) : Allowed b a :=
  ⟨p.2.1,p.1,p.2.2.elim (fun h => .inr (.inl h))
    (fun h => h.elim Or.inl (fun u => .inr (.inr u.symm)))⟩

theorem reduced (x : Fields.Data H T S) (p : Arms H T S)
    (ok : Allowed p.1 p.2) : (reduce p).value x = Fields.diff x p := by
  rcases p with ⟨a,b⟩
  change Allowed a b at ok
  obtain ⟨ha,hb,h⟩ := ok
  rcases h with rfl|rfl|⟨rfl,rfl⟩
  · cases b <;> simp [Plain] at hb <;>
      simp [reduce,operand,Instruction.value,Address.read,signed,Fields.diff,Fields.Atom.value]
  · cases a <;> simp [Plain] at ha <;>
      simp [reduce,operand,Instruction.value,Address.read,signed,Fields.diff,Fields.Atom.value]
  · simp [reduce,Instruction.value,Fields.diff,Fields.Atom.value]

variable [DecidableEq H] [DecidableEq T] [DecidableEq S]
abbrev RowIndex (H T S : Type) := Option (GeneralRows H T S × Bool)

def instruction (row : RowIndex H T S) (col : Col H T S) (guess : Bool) :
    Instruction H T S :=
  reduce (Fields.code Direct.gen (fun _ => guess) row col)

private theorem paired (r : GeneralRows H T S) (b : Bool) (j : Option (Var H T S)) :
    Allowed ((Direct.gen r b).left j) ((Direct.gen r b).right j) := by
  rcases r with (a|⟨t,i⟩|⟨h,t⟩)|⟨h,t,u,k⟩
  · simp only [Direct.gen,Direct.base,Direct.point]
    cases j <;> simp only [Fields.cst] <;> split_ifs <;> simp [Allowed,Plain]
  · rcases j with _|⟨a,u,g⟩|p <;>
      simp only [Direct.gen,Direct.base,Direct.total,Fields.cst] <;>
      (try split_ifs) <;> simp [Allowed,Plain]
  · rcases j with _|⟨a,u,g⟩|p <;>
      simp only [Direct.gen,Direct.base,if_true,Direct.spend,Fields.cst] <;>
      (try split_ifs) <;> simp [Allowed,Plain]
  · cases b
    · rcases j with _|⟨a,u,g⟩|p <;>
        simp only [Direct.gen,Direct.spend,Fields.cst] <;>
        (try split_ifs) <;> simp [Allowed,Plain]
    · simp only [Direct.gen,Direct.point]
      (try split_ifs) <;> simp [Allowed,Plain]

theorem allowed (b : GeneralRows H T S → Bool) (row : RowIndex H T S) (col : Col H T S) :
    let p := Fields.code Direct.gen b row col
    Allowed p.1 p.2 := by
  rcases row with _|⟨r,k⟩
  · rcases col with _|_|j <;> simp [Fields.code,Allowed,Plain]
  · cases col with
    | none =>
      simp only [Fields.code,Fields.arms]
      (try split_ifs) <;> simp [Allowed,Plain]
    | some j =>
      simp only [Fields.code,Fields.arms]
      split
      · exact paired _ _ _
      · exact (paired _ _ _).swap

def guessBit (b : GeneralRows H T S → Bool) : RowIndex H T S → Bool
  | none => false
  | some (r,_) => b r

theorem correct (x : Fields.Data H T S) (b : GeneralRows H T S → Bool)
    (row : RowIndex H T S) (col : Col H T S) :
    (instruction row col (guessBit b row)).value x =
      Fields.diff x (Fields.code Fields.gen b row col) := by
  rw [← Direct.gen_eq, ← reduced x _ (allowed b row col)]
  rcases row with _|⟨r,k⟩
  · rcases col with _|_|j <;> rfl
  · rfl


/-! Bit-level signs. The length-prefixed numerator starts with the three
bits 100 exactly at zero. This prevents a spurious negative zero. -/

def zeroHead : Word → Bool
  | true :: false :: false :: _ => true
  | _ => false

def flip : Word → Word
  | [] => []
  | b::w => (if zeroHead w then false else !b) :: w

theorem zeroHead_pair (n : ℕ) (u : Word) :
    zeroHead (pair (digits n) u) = decide (n = 0) := by
  rcases n with _|_|n
  · rw [show digits 0 = [false] by simp [digits,List.ofFn_succ]]; rfl
  · have ho : Nat.log2 1 < 1 := (Nat.log2_lt (by decide)).mpr (by decide)
    rw [show digits (0+1) = [true] by simp [digits,List.ofFn_succ, show Nat.log2 1 = 0 by omega]]
    rfl
  · have h : 1 ≤ (n+2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    rw [pair,unary,show (digits (n+2)).length = (n+2).log2+1 by simp [digits]]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,Nat.add_comm 1]
    simp [List.replicate_succ,zeroHead]

theorem flip_field (q : ℚ) : flip (field q) = field (-q) := by
  simp only [field,flip,zeroHead_pair,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,
    Int.natAbs_neg,List.cons.injEq,and_true]
  by_cases hn : q.num = 0
  · simp [hn]
  · rcases lt_or_gt_of_ne hn with h|h
    · simp [hn,h,not_lt_of_ge h.le]
    · simp [hn,h,not_lt_of_ge h.le]

def signField (neg : Bool) (w : Word) : Word := if neg then flip w else w

theorem sign_field (n : Bool) (q : ℚ) : signField n (field q) = field (signed n q) := by
  cases n
  · rfl
  · exact flip_field _

variable {h t s : ℕ}

def Address.offset : Address (Fin h) (Fin t) (Fin s) → ℕ
  | .price u i => u.val*(2*s+h)+2*i.val
  | .supply u i => u.val*(2*s+h)+(2*i.val+1)
  | .income k u => u.val*(2*s+h)+(2*s+k.val)

theorem Address.offset_lt (a : Address (Fin h) (Fin t) (Fin s)) :
    a.offset < t*(2*s+h) := by
  have aux (u : Fin t) (k : ℕ) (hk : k < 2*s+h) :
      u.val*(2*s+h)+k < t*(2*s+h) :=
    (Nat.add_lt_add_left hk _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)
  cases a <;> unfold Address.offset <;> apply aux <;> omega

def pairs (x : Input h t s) (u : Fin t) : List Word :=
  (List.ofFn fun i => [field (x.p u i),field (x.w u i)]).flatten

def block (x : Input h t s) (u : Fin t) : List Word :=
  pairs x u ++ List.ofFn fun k => field (x.m k u)

def fields (x : Input h t s) : List Word := (List.ofFn (block x)).flatten

theorem source_fields (x : Input h t s) :
    source .general x = header h s t ++ (fields x).flatten := by
  simp [source,fields,List.flatten_flatten,List.map_ofFn,Function.comp_def,block,pairs,
    Model.observed]

private theorem uniform {α : Type} {n : ℕ} (f : Fin n → List α) (w : ℕ)
    (len : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,len,ih _ (fun i => len _),
      Nat.succ_mul,Nat.add_comm]

private theorem locate {α : Type} {n : ℕ} (f : Fin n → List α) (w : ℕ)
    (len : ∀ i, (f i).length = w) (i : Fin n) (k : ℕ) (hk : k < w) :
    (List.ofFn f).flatten[i.val*w+k]? = (f i)[k]? := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      exact List.getElem?_append_left (by rw [len]; exact hk)
    · rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),len,
        show j.val*w+w+k-w = j.val*w+k by omega]
      exact ih (fun i => f i.succ) (fun i => len _) j

theorem pairs_length (x : Input h t s) (u : Fin t) : (pairs x u).length = 2*s :=
  (uniform _ 2 (fun _ => rfl)).trans (Nat.mul_comm _ _)

theorem block_length (x : Input h t s) (u : Fin t) : (block x u).length = 2*s+h := by
  rw [block,List.length_append,pairs_length,List.length_ofFn]

theorem fields_length (x : Input h t s) : (fields x).length = t*(2*s+h) :=
  uniform _ _ (block_length x)

theorem read_field (x : Input h t s) (a : Address (Fin h) (Fin t) (Fin s)) :
    (fields x)[a.offset]? = some (field (a.read (data x false))) := by
  cases a with
  | price u i =>
    rw [Address.offset,fields,locate _ _ (block_length x) _ _ (by omega),block,
      List.getElem?_append_left (by rw [pairs_length]; omega),pairs,
      show 2*i.val = i.val*2+0 by omega,locate _ 2 (fun _ => rfl) _ _ (by decide)]
    rfl
  | supply u i =>
    rw [Address.offset,fields,locate _ _ (block_length x) _ _ (by omega),block,
      List.getElem?_append_left (by rw [pairs_length]; omega),pairs,
      show 2*i.val+1 = i.val*2+1 by omega,locate _ 2 (fun _ => rfl) _ _ (by decide)]
    rfl
  | income k u =>
    rw [Address.offset,fields,locate _ _ (block_length x) _ _ (by omega),block,
      List.getElem?_append_right (by rw [pairs_length]; omega),pairs_length,
      Nat.add_sub_cancel_left,List.getElem?_ofFn,dif_pos k.isLt]
    rfl


/-- At the binary level, an instruction copies one self-delimited input
field or uses a constant. Canonicalizing the sign takes only a prefix test. -/
def Instruction.write (input : List Word) : Instruction (Fin h) (Fin t) (Fin s) → Word
  | .zero => field 0
  | .one n => signField n (field 1)
  | .copy n a => signField n (input[a.offset]?.getD [])

theorem write_correct (x : Input h t s) (i : Instruction (Fin h) (Fin t) (Fin s)) :
    i.write (fields x) = field (i.value (data x false)) := by
  cases i <;> simp [Instruction.write,read_field,sign_field,Instruction.value]

def write (h t s : ℕ) (input : List Word) (z : Word) : Word :=
  let rs := genList h t s
  let rows := (rs.prod Listing.bool).opt.items
  let cols := (varList h t s).opt.items
  let b := select rs.items z
  unary rows.length ++ unary cols.length ++ chunks rows fun i =>
    (instruction i none (guessBit b i)).write input ++
      chunks cols (fun j => (instruction i (some j) (guessBit b i)).write input)

theorem write_build (x : Input h t s) (z : Word) :
    write h t s (fields x) z = build .general x z := by
  simp only [write,write_correct,correct,build,run,emit,Fields.matrix,Direct.gen_eq]

/-- A sufficient binary compilation task containing no numerical
operations on the stored rationals. -/
def CopyBuilder : Prop :=
  ∃ f, Poly f ∧ ∀ {h t s : ℕ} (x : Input h t s) (z : Word),
    f (pair (header h s t ++ (fields x).flatten) z) = write h t s (fields x) z

theorem builder (hw : CopyBuilder) : Builder .general := by
  obtain ⟨f,hf,he⟩ := hw
  refine ⟨f,hf,fun x z => ?_⟩
  rw [source_fields,he,write_build]

omit [DecidableEq H] [DecidableEq S] in
theorem compiler [Fintype H] [Fintype S] (hw : CopyBuilder) : Compiler H S .general :=
  MatrixOrder.compiler (builder hw)

end Equilibrium.Complexity.MatrixOrder.GeneralEntry

