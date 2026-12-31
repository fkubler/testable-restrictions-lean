import Equilibrium.BlockData
import Equilibrium.TableBlocks
import Equilibrium.GeneralCompiler

/-! No advice or additional computation hypotheses are used by either
of the positive-integer, three-agent reductions. -/
namespace Equilibrium.Complexity.Uniform
open MatrixOrder ThreeAgents Verifier.Replication
noncomputable section
variable {X : Type} {x : X → Word} {v c : X → ℕ}
variable {t : (i : X) → Day (v i) (c i)} {l : (i : X) → Idx (v i)}

theorem factorPT (x : X → Word) (k : ℕ) :
    PZ x (fun _ => Verifier.factor (Fin k)) := by
  simpa only [Verifier.factor,Nat.cast_ofNat] using
    (PZ.const x 100).mul ((PZ.const x (Fintype.card (Fin k))).add (PZ.const x 3))

theorem Block.lowStock (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool)
    (k : ℕ) (g : Bool) :
    PZ x (fun i => UniformPair.stock (form (c i) (l i) b) (Fin k) (t i) g) := by
  have p := ht.pay hv hl b
  have a := ht.first hv hl b
  have z := PZ.const x (Fintype.card (Fin k))
  cases g
  · have r : PZ x (fun i => if cl (t i) then 1 else 2) := by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using ht.branch 1 2
    exact ((factorPT x k).mul a).add (z.mul r)
  · exact ((factorPT x k).mul ((((p 0).add (p 1)).add (p 2)).sub (ht.price.mul a))).add z

theorem Block.highStock (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool)
    (k : ℕ) (g : Bool) :
    PZ x (fun i => UniformHigh.stock (form (c i) (l i) b) (Fin k) (t i) g) := by
  have p := ht.payHigh hv hl b
  have a := ht.first hv hl b
  have z := PZ.const x (Fintype.card (Fin k))
  cases g
  · have r : PZ x (fun i => if cl (t i) then 1 else 2) := by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using ht.branch 1 2
    exact ((factorPT x k).mul a).add (z.mul r)
  · have r : PZ x (fun i => if cl (t i) then 4 else 3) := by
      simpa only [Nat.cast_ofNat] using ht.branch 4 3
    exact ((factorPT x k).mul ((((p 0).add (p 1)).add (p 2)).sub (ht.high.mul a))).add (z.mul r)

theorem Block.slot (ht : Block x t) (l : (i : X) → Idx (v i)) (b : Bool) (a : Person) :
    ∃ h, ∀ i, (Verifier.permutation (form (c i) (l i) b) (t i)).symm a = h := by
  by_cases h : Nonempty X
  · obtain ⟨j⟩ := h
    exact ⟨(Verifier.permutation (form (c j) (l j) b) (t j)).symm a,
      fun i => by rw [ht.same l b i j]⟩
  · exact ⟨0,fun i => (h ⟨i⟩).elim⟩

theorem Block.lowMoney (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool)
    (k : ℕ) (a : TwoGoods.Agents k) :
    PZ x (fun i => UniformPair.money (form (c i) (l i) b) (Fin k) a (t i)) := by
  cases a with
  | inl a =>
    obtain ⟨h,e⟩ := ht.slot l b a
    simp only [UniformPair.money,e]
    exact (factorPT x k).mul (ht.pay hv hl b h)
  | inr _ => simpa only [Nat.cast_ofNat] using PZ.const x 3

theorem Block.highMoney (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool)
    (k : ℕ) (a : TwoGoods.Agents k) :
    PZ x (fun i => UniformHigh.money (form (c i) (l i) b) (Fin k) a (t i)) := by
  cases a with
  | inl a =>
    obtain ⟨h,e⟩ := ht.slot l b a
    simp only [UniformHigh.money,e]
    exact (factorPT x k).mul (ht.payHigh hv hl b h)
  | inr _ => simpa only [Nat.cast_ofNat] using ht.branch 14 7

theorem prepare (k n : ℕ) : Prepare (design k n) .general := by
  apply blocksPrepare _ _ (fun d => (lowCell k n d).out) (fun _ _ => rfl) (lowCell_lookup k n)
  intro X x v c hv t ht l hl b
  let F (i : X) := form (c i) (l i) b
  have data (i : X) := UniformPair.replicated_data (F i) (Fin k) n (t i)
  have scale := (PZ.const x n).add (PZ.one x)
  apply rowPT (fun i => prices n UniformPair.price (t i))
    (fun i => supplies n (UniformPair.stock (F i) (Fin k)) (t i))
    (fun i h => incomes n (UniformPair.money (F i) (Fin k)) h (t i))
  · intro j
    have p : PZ x (fun i => prices n UniformPair.price (t i) j) := by
      cases j
      · exact ht.price
      · exact PZ.one x
    exact p.small (fun i => (data i j (.inl 0)).1)
  · intro j
    have p : PZ x (fun i => supplies n (UniformPair.stock (F i) (Fin k)) (t i) j) := by
      cases j
      · exact scale.mul (ht.lowStock hv hl b k false)
      · exact ht.lowStock hv hl b k true
    exact p.small (fun i => (data i j (.inl 0)).2.1)
  · intro h
    exact (scale.mul (ht.lowMoney hv hl b k h)).small (fun i => (data i none h).2.2)

theorem prepareHigh (k : ℕ) (eu strict : Bool) :
    Prepare (highDesign k) (.separable eu strict) := by
  apply blocksPrepare _ _ (fun d => (highCell k d).out) (fun _ _ => rfl)
    (fun v c => highCell_lookup k v c eu strict)
  intro X x v c hv t ht l hl b
  let F (i : X) := form (c i) (l i) b
  have data (i : X) := UniformHigh.data (F i) (Fin k) (t i)
  apply rowPT (fun i => Verifier.price (t i)) (fun i => UniformHigh.stock (F i) (Fin k) (t i))
    (fun i h => UniformHigh.money (F i) (Fin k) h (t i))
  · intro j
    have p : PZ x (fun i => Verifier.price (t i) j) := by
      cases j
      · exact ht.high
      · exact PZ.one x
    exact p.small (fun i => (data i j (.inl 0)).1)
  · exact fun j => (ht.highStock hv hl b k j).small (fun i => (data i j (.inl 0)).2.1)
  · exact fun h => (ht.highMoney hv hl b k h).small (fun i => (data i false h).2.2)

theorem reduce4 (k n : ℕ) : Reduces sat (market (TwoGoods.Agents k) (Goods n) .general) :=
  karp _ _ (locality k n) (faithful k n) Reader.tableReader (prepare k n)

theorem reduce5 (k : ℕ) (eu strict : Bool) :
    Reduces sat (market (TwoGoods.Agents k) Bool (.separable eu strict)) :=
  karp _ _ (high_locality k eu strict) (high_faithful k eu strict)
    Reader.tableReader (prepareHigh k eu strict)

theorem theorem4 (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (market (TwoGoods.Agents k) (Goods n) .general) :=
  complete_of satHard (reduce4 k n) (general_np _ _ lp)

theorem strong4 (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted .general (Strong.Low k n)) :=
  on_subset (locality k n) (faithful k n) _ (low_data k n) satHard lp
    Reader.tableReader (prepare k n) (general_compiler _ _)

end
end Equilibrium.Complexity.Uniform
