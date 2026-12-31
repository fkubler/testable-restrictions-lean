import Equilibrium.CellPT
import Equilibrium.NatField

/-! Polynomial functions into the canonical low-bit-first digit encoding. -/
namespace Equilibrium.Complexity

def BN {X : Type} (x : X → Word) (n : X → ℕ) := PT x (fun i => digits (n i))

variable {X Y : Type} {x : X → Word} {m n : X → ℕ} {b : X → Bool}

theorem digits_length (n : ℕ) : (digits n).length = n.log2+1 := by simp [digits]

theorem digits_lt_pow (n : ℕ) : n < 2^(digits n).length := by
  rw [digits_length]
  exact Nat.lt_log2_self

theorem digits_bound {n k : ℕ} (hk : 0 < k) (h : n < 2^k) : (digits n).length ≤ k := by
  rw [digits_length]
  by_cases e : n = 0
  · simpa [e] using hk
  exact (Nat.log2_lt e).mpr h

theorem digits_mono {a b : ℕ} (h : a ≤ b) : (digits a).length ≤ (digits b).length :=
  digits_bound (by rw [digits_length]; omega) (h.trans_lt (digits_lt_pow b))

namespace BN

theorem word (h : BN x n) : PT x (fun i => digits (n i)) := h

theorem const (x : X → Word) (a : ℕ) : BN x (fun _ => a) := PT.const x (digits a)

theorem ofUnary (h : PN x n) : BN x n := h.binary

theorem length (h : BN x n) : PN x (fun i => (digits (n i)).length) := h.word.length

theorem change (h : BN x m) (e : ∀ i, m i = n i) : BN x n := funext e ▸ h

theorem pull (h : BN x n) (u : Y → X) : BN (fun i => x (u i)) (fun i => n (u i)) :=
  h.word.pull u

theorem choose (h : PB x b) (p : BN x m) (q : BN x n) :
    BN x (fun i => if b i then m i else n i) := by
  apply (h.choose p.word q.word).changeOut
  intro i
  cases e : b i <;> simp [e]

theorem succ (h : BN x n) : BN x (fun i => n i+1) :=
  h.word.trans ⟨_,NatField.poly_increment,fun i => NatField.increment_digits (n i)⟩

end BN
end Equilibrium.Complexity
