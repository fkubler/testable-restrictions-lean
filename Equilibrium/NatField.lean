import Equilibrium.StackIter
import Equilibrium.WordOps

/-!
# From a unary counter to the binary rational field of a natural number

The encoder iterates a carry operation on the low-bit-first digit word.
It handles zero, including its single zero digit, and the extra leading
digit produced at powers of two. The denominator of a natural is one.
-/
namespace Equilibrium.Complexity
namespace NatField
open Stack Stack.Attach

def increment : Word → Word
  | [] => [true]
  | false :: u => true :: u
  | true :: u => false :: increment u

theorem digits_zero : digits 0 = [false] := by simp [digits]

theorem digits_one : digits 1 = [true] := by
  simp [digits,show Nat.log2 1 = 0 by rw [Nat.log2,if_neg (by decide)]]

/-- Expose the least significant digit and retain exactly the necessary
higher digits. The assumption avoids appending an unwanted zero. -/
theorem digits_cons (n : ℕ) (hn : 2 ≤ n) :
    digits n = n.testBit 0 :: digits (n/2) := by
  have lg : n.log2 = (n/2).log2+1 := by rw [Nat.log2,if_pos hn]
  have cast {p q : ℕ} (h : p = q) (i : Fin p) : (Fin.cast h i).val = i.val := rfl
  simp only [digits,lg,List.ofFn_succ,Fin.val_succ,Fin.val_zero,cast,Nat.testBit_succ]

theorem increment_digits (n : ℕ) : increment (digits n) = digits (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [digits_zero,digits_one]
      rfl
    by_cases he : n%2 = 0
    · rw [digits_cons n (by omega),digits_cons (n+1) (by omega),
        Nat.mod_two_eq_zero_iff_testBit_zero.mp he,
        Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega),increment,
        show (n+1)/2 = n/2 by omega]
    · by_cases ho : n = 1
      · subst n
        rw [digits_one,digits_cons 2 (by omega),show 2/2 = 1 by rfl,digits_one]
        rfl
      rw [digits_cons n (by omega),digits_cons (n+1) (by omega),
        Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega),
        Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega),increment,ih (n/2) (by omega),
        show (n+1)/2 = n/2 + 1 by omega]

private def state (x z : Word) : Bank (Tape Unit) := bank () (init () []) x [] z
private def save : Action := fun _ _ _ => (.pop,.keep,.push false)
private def carry := Cmd.loop (pred ()) (step () save)

private theorem carry_runs (x z : Word) :
    ∃ y u r, Runs carry (state x z) (state y u) r ∧
      u.reverse ++ (true :: y.tail) = z.reverse ++ increment x ∧
      r + 2*u.length ≤ 4*x.length + 2*z.length + 1 := by
  induction x generalizing z with
  | nil => exact ⟨[],z,1,.stop rfl,rfl,by simp; omega⟩
  | cons a x ih =>
    cases a with
    | false => exact ⟨false::x,z,1,.stop rfl,rfl,by omega⟩
    | true =>
      obtain ⟨y,u,r,run,eq,le⟩ := ih (false::z)
      refine ⟨y,u,_,.more rfl (step_ok () (init () []) (true::x) [] z save) run,?_,?_⟩
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,increment] using eq
      · simp only [List.length_cons] at le ⊢
        omega

private def pop : Action := fun _ _ _ => (.pop,.keep,.keep)
private def push : Action := fun _ _ _ => (.push true,.keep,.keep)
private def update := Cmd.seq carry
  (.seq (step () pop) (.seq (step () push) (restore ())))

theorem poly_increment : Poly increment := by
  refine compile (.inl ()) update increment 4 1 ?_
  intro w
  obtain ⟨y,u,r,hr,eq,le⟩ := carry_runs w []
  rw [List.reverse_nil,List.nil_append] at eq
  have finish := restore_ok () (init () []) (true::y.tail) [] u
  rw [eq] at finish
  rw [init_bank () []]
  refine ⟨_,_,.seq hr (.seq (step_ok () (init () []) y [] u pop)
    (.seq (step_ok () (init () []) y.tail [] u push) finish)),?_,rfl⟩
  simp only [List.length_nil,budget,pow_one] at le ⊢
  omega


end NatField

variable {X : Type*} {x : X → Word} {n : X → ℕ}

/-- The exact binary word used by the rational input format. -/
theorem PN.binary (h : PN x n) : PT x (fun i => digits (n i)) := by
  refine PT.trajectory (u := fun _ j => digits j) (PT.const _ (digits 0)) h
    ⟨_,NatField.poly_increment,fun p => NatField.increment_digits p.2.val⟩ 1 1 ?_
  intro i j hj
  have lg := Nat.log2_le_self j
  simp only [budget,pow_one,one_mul,pair,unary,List.length_append,List.length_replicate,
    List.length_singleton]
  rw [show (digits j).length = j.log2+1 by simp [digits]]
  omega

theorem natural_field (n : ℕ) :
    field (n : ℚ) = false :: pair (digits n) (unary (digits 1).length ++ digits 1) := by
  simp [field]

/-- The nonnegative sign, self-delimited numerator and denominator one
agree with the original field function, including for the value zero. -/
theorem PN.field (h : PN x n) : PT x (fun i => Complexity.field (n i : ℚ)) := by
  have body := h.binary.both (PT.const x (unary (digits 1).length ++ digits 1))
  exact ((PT.const x [false]).append body).changeOut (fun i => (natural_field (n i)).symm)

end Equilibrium.Complexity
