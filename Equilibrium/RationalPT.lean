import Equilibrium.BinaryCore
import Equilibrium.ReadField

/-! Exact rational arithmetic on the original reduced-fraction encoding.
Internally a fraction is a difference of naturals over a positive natural.
The arithmetic operations below are parameterized by binary natural
programs to keep the value proofs independent of their implementation. -/
namespace Equilibrium.Complexity
noncomputable section
open Stack

structure Arithmetic : Prop where
  add {X : Type} {x : X → Word} {m n : X → ℕ} : BN x m → BN x n → BN x (fun i => m i + n i)
  sub {X : Type} {x : X → Word} {m n : X → ℕ} : BN x m → BN x n → BN x (fun i => m i - n i)
  mul {X : Type} {x : X → Word} {m n : X → ℕ} : BN x m → BN x n → BN x (fun i => m i * n i)
  le {X : Type} {x : X → Word} {m n : X → ℕ} :
    BN x m → BN x n → PB x (fun i => decide (m i ≤ n i))
  gcd {X : Type} {x : X → Word} {m n : X → ℕ} :
    BN x m → BN x n → BN x (fun i => Nat.gcd (m i) (n i))
  div {X : Type} {x : X → Word} {m n : X → ℕ} :
    BN x m → BN x n → BN x (fun i => m i / n i)

def RQ {X : Type} (x : X → Word) (q : X → ℚ) : Prop :=
  ∃ a b d : X → ℕ, BN x a ∧ BN x b ∧ BN x d ∧ ∀ i, 0 < d i ∧
    q i = ((a i : ℚ) - b i) / d i

namespace RQ
variable {X : Type} {x : X → Word} {q r : X → ℚ}

theorem rest {w : X → Word} {b : X → Bool} (h : PT x (fun i => b i :: w i)) : PT x w := by
  apply h.trans
  obtain ⟨f,hf,e⟩ := compilePartial () (Cmd.step (fun _ _ => Op.pop)) 1 1
  refine ⟨f,hf,fun i => ?_⟩
  apply Eq.trans (e _ _ _ (.step _ _) (by simp [budget]))
  rfl

theorem read (h : PT x (fun i => field (q i))) : RQ x q := by
  have s : PB x (fun i => decide ((q i).num < 0)) := by
    exact h.getBit (n:=fun _ => 0) (PT.const _ (unary 0))
  have p : PT x (fun i => pair (digits (q i).num.natAbs) (delimit (digits (q i).den))) :=
    rest (b:=fun i => decide ((q i).num < 0)) h
  have a : BN x (fun i => (q i).num.natAbs) := p.left
  have d : BN x (fun i => (q i).den) := PT.natTail
    (n:=fun i => (digits (q i).den).length) (w:=fun i => digits (q i).den) p.right
  refine ⟨_,_,_,BN.choose s (BN.const x 0) a,BN.choose s a (BN.const x 0),d,fun i => ⟨(q i).pos,?_⟩⟩
  have t := Rat.num_divInt_den (q i)
  rw [Rat.divInt_eq_div,Int.cast_natCast] at t
  refine t.symm.trans ?_
  congr 1
  dsimp only
  by_cases e : (q i).num < 0
  · have v : (q i).num = -((q i).num.natAbs : ℤ) := by omega
    simp [e]
    exact_mod_cast v
  · have v : (q i).num = ((q i).num.natAbs : ℤ) := by omega
    simp [e]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) v

theorem ofNat {n : X → ℕ} (h : BN x n) : RQ x (fun i => (n i : ℚ)) :=
  ⟨n,fun _ => 0,fun _ => 1,h,BN.const _ _,BN.const _ _,fun _ => ⟨by simp,by simp⟩⟩

theorem const (x : X → Word) (z : ℚ) : RQ x (fun _ => z) := read (PT.const x _)
theorem change (h : RQ x q) (e : ∀ i, q i = r i) : RQ x r := funext e ▸ h

theorem neg (h : RQ x q) : RQ x (fun i => -q i) := by
  obtain ⟨a,b,d,ha,hb,hd,e⟩ := h
  refine ⟨b,a,d,hb,ha,hd,fun i => ⟨(e i).1,?_⟩⟩
  simp only [(e i).2,← neg_div,neg_sub]

theorem add (h : RQ x q) (j : RQ x r) (A : Arithmetic) : RQ x (fun i => q i + r i) := by
  obtain ⟨a,b,d,ha,hb,hd,e⟩ := h
  obtain ⟨u,v,z,hu,hv,hz,f⟩ := j
  refine ⟨_,_,_,A.add (A.mul ha hz) (A.mul hu hd),A.add (A.mul hb hz) (A.mul hv hd),
    A.mul hd hz, fun i => ⟨Nat.mul_pos (e i).1 (f i).1,?_⟩⟩
  have hd' : (d i : ℚ) ≠ 0 := by exact_mod_cast (e i).1.ne'
  have hz' : (z i : ℚ) ≠ 0 := by exact_mod_cast (f i).1.ne'
  simp only [(e i).2,(f i).2,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem sub (h : RQ x q) (j : RQ x r) (A : Arithmetic) : RQ x (fun i => q i - r i) := by
  simpa only [sub_eq_add_neg] using h.add j.neg A

theorem mul (h : RQ x q) (j : RQ x r) (A : Arithmetic) : RQ x (fun i => q i * r i) := by
  obtain ⟨a,b,d,ha,hb,hd,e⟩ := h
  obtain ⟨u,v,z,hu,hv,hz,f⟩ := j
  refine ⟨_,_,_,A.add (A.mul ha hu) (A.mul hb hv),A.add (A.mul ha hv) (A.mul hb hu),
    A.mul hd hz, fun i => ⟨Nat.mul_pos (e i).1 (f i).1,?_⟩⟩
  simp only [(e i).2,(f i).2,Nat.cast_add,Nat.cast_mul,div_mul_div_comm]
  congr 1
  ring

private theorem naturalRatio (a d : ℕ) (h : 0 < d) :
    field ((a : ℚ) / d) =
      false :: pair (digits (a / Nat.gcd a d)) (delimit (digits (d / Nat.gcd a d))) := by
  have eq : (a : ℚ) / d = Rat.normalize (a : ℤ) d h.ne' := by
    rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
    simp
  rw [eq,Rat.normalize_eq]
  simp [field,← Int.natCast_ediv,delimit]

theorem writeRatio {a d : X → ℕ} (ha : BN x a) (hd : BN x d) (h : ∀ i, 0 < d i)
    (A : Arithmetic) : PT x (fun i => field ((a i : ℚ) / d i)) := by
  have g := A.gcd ha hd
  refine ((PT.const _ [false]).append
    ((A.div ha g).word.both (A.div hd g).word.delimit)).changeOut ?_
  exact fun i => (naturalRatio _ _ (h i)).symm

theorem writeNeg (h : PT x (fun i => field (q i))) : PT x (fun i => field (-q i)) := by
  obtain ⟨f,hf,r⟩ := ReadField.polynomial
  apply ((PT.const x (unary 0 ++ [true])).append h).trans
  refine ⟨f,hf,fun i => ?_⟩
  simpa only [ReadField.input,ReadField.encoded,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc,List.singleton_append,if_true,
    List.getElem_cons_zero] using r [q i] 0 true (by simp)

theorem write (h : RQ x q) (A : Arithmetic) : PT x (fun i => field (q i)) := by
  obtain ⟨a,b,d,ha,hb,hd,e⟩ := h
  refine ((A.le hb ha).choose (writeRatio (A.sub ha hb) hd (fun i => (e i).1) A)
    (writeNeg (writeRatio (A.sub hb ha) hd (fun i => (e i).1) A))).changeOut ?_
  intro i
  by_cases le : b i ≤ a i
  · simp only [(e i).2,decide_eq_true le,if_true,Nat.cast_sub le]
  · have lt := Nat.le_of_not_ge le
    simp only [(e i).2,decide_eq_false le,Bool.false_eq_true,if_false,Nat.cast_sub lt,← neg_div,neg_sub]
end RQ
end
end Equilibrium.Complexity
