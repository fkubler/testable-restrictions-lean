import Equilibrium.Complexity

/-!
# NP membership via a binary guess and a rational matrix

The compiler premise concerns only arithmetic, indexing and writing the
displayed matrix. Its specification contains no LP feasibility test.
-/
namespace Equilibrium.Complexity
noncomputable section
open Certificates Fintype
open scoped Classical

variable {X : Type*}

def unpack {R : Type} [Fintype R] (i : R ≃ Fin (card R)) (z : Word) (r : R) :=
  z[(i r).val]?.getD false

theorem pack_exists {R : Type} [Fintype R] (i : R ≃ Fin (card R)) (b : R → Bool) :
    ∃ z : Word, z.length = card R ∧ unpack i z = b := by
  refine ⟨List.ofFn (fun j => b (i.symm j)),List.length_ofFn,?_⟩
  funext r
  have h := (i r).isLt
  simp [unpack,List.getElem?_eq_getElem,h]

/-- Short guesses are padded with false, and trailing bits are ignored.
The compiler can choose any consistent indexing of the finite sets. -/
def WritesMatrices (code : X → Word) (a : X → Test) :=
  ∃ f, Poly f ∧ ∀ x, ∃ i : (a x).R ≃ Fin (card (a x).R),
    ∀ z, ∃ M : Matrix, Same ((a x).result (unpack i z)) M ∧
      f (pair (code x) z) = M.code

theorem member (P : Language X) (a : X → Test)
    (correct : ∀ x, P.yes x ↔ ∃ b, verifies (a x).A b)
    (size : ∀ x, card (a x).R ≤ budget 5 5 (P.code x).length)
    (lp : PolynomialLP) (hw : WritesMatrices P.code a) : InNP P := by
  obtain ⟨g,hg,solver⟩ := lp
  obtain ⟨f,hf,compiler⟩ := hw
  refine ⟨5,5,g ∘ f,.seq hf hg,fun x => ?_⟩
  obtain ⟨i,hi⟩ := compiler x
  rw [correct]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨z,l,e⟩ := pack_exists i b
    obtain ⟨M,hm,he⟩ := hi z
    refine ⟨z,l.le.trans (size x),?_⟩
    rw [Function.comp_apply,he,Matrix.code,solver]
    rw [e] at hm
    exact hm.valid.mp hb
  · rintro ⟨z,_,hz⟩
    obtain ⟨M,hm,he⟩ := hi z
    rw [Function.comp_apply,he,Matrix.code,solver] at hz
    exact ⟨_,hm.valid.mpr hz⟩

/-- The order on dates is included so the serializer never has to extract
the order from the contents of the sample. -/
structure Sample (H S : Type) where
  T : Type
  [ft : Fintype T]
  [nt : Nonempty T]
  order : List T
  covers : ∀ t, t ∈ order
  count : order.length = card T
  p : T → S → ℚ
  w : T → S → ℚ
  m : H → T → ℚ
  hp : ∀ t i, 0 < p t i
attribute [instance] Sample.ft Sample.nt

inductive Model where
  | general
  | separable (eu strict : Bool)
  | hidden

variable {H S : Type} [Fintype H] [Fintype S] [Nonempty S]

def Model.observed : Model → Bool
  | .hidden => false
  | _ => true

def rowWord (income : Bool) (p w : S → ℚ) (m : H → ℚ) :=
  vector (fun i => field (p i) ++ field (w i)) ++
    if income then vector (fun h => field (m h)) else []

def Sample.row (x : Sample H S) (a : Model) (t : x.T) :=
  rowWord a.observed (x.p t) (x.w t) (fun h => x.m h t)

def header (h s t : ℕ) := unary h ++ unary s ++ unary t
def Sample.code (a : Model) (x : Sample H S) :=
  header (card H) (card S) (card x.T) ++
    (x.order.map (x.row a)).flatten

def weight (S : Type) [Fintype S] (eu : Bool) (_ : S) : ℚ :=
  if eu then 1 / card S else 1

theorem weight_pos (eu : Bool) (i : S) : 0 < weight S eu i := by
  have hc : 0 < card S := card_pos
  unfold weight
  split <;> positivity

def yes (x : Sample H S) : Model → Prop
  | .general => General x.p x.w x.m x.hp
  | .separable eu strict => Separable x.p x.w x.m (fun _ => weight S eu) eu strict
  | .hidden => CommonBeliefs.Rational H (reals x.p) (fun i => (weight S true i : ℝ)) (reals x.w)

def market (H S : Type) [Fintype H] [Fintype S] [Nonempty S] (a : Model) :
    Language (Sample H S) := ⟨Sample.code a,fun x => yes x a⟩


def formTest {R V : Type} [Fintype R] [Fintype V] (A : Table R V) : Test :=
  { R := R, V := V, A := A }

def test (a : Model) (x : Sample H S) : Test :=
  match a with
  | .general => formTest (generalTable x.p x.w x.m)
  | .separable eu strict =>
      formTest (sepTable x.p x.w (some x.m) (fun _ => weight S eu) eu strict)
  | .hidden => formTest (sepTable (H := H) x.p x.w none (fun _ => weight S true) true true)

theorem correct (a : Model) (x : Sample H S) :
    (market H S a).yes x ↔ ∃ b, verifies (test a x).A b := by
  cases a with
  | general => exact general_iff x.p x.w x.m x.hp
  | separable eu strict =>
    exact separable_iff x.p x.w x.m (fun _ => weight S eu) eu strict x.hp (fun _ => weight_pos eu)
  | hidden => exact hidden_iff H x.p x.w (weight S true) x.hp (weight_pos true)

omit [Nonempty S] in
theorem guess_size (a : Model) (x : Sample H S) :
    card (test a x).R ≤ budget 5 5 (Sample.code a x).length := by
  have bound : card H + card S + card x.T ≤ (Sample.code a x).length := by
    simp only [Sample.code,header,unary,List.length_append,List.length_replicate]
    omega
  have hr : card (test a x).R = generalBits (card H) (card x.T) (card S) ∨
            card (test a x).R = sepBits (card H) (card x.T) (card S) := by
    cases a
    · exact .inl (general_size H x.T S).1
    · exact .inr (sep_size H x.T S).1
    · exact .inr (sep_size H x.T S).1
  exact (polynomial_packet (n := (Sample.code a x).length+1) (d := 0) (l := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr).1

def Compiler (H S : Type) [Fintype H] [Fintype S] (a : Model) :=
  WritesMatrices (Sample.code (H := H) (S := S) a) (test a)

theorem inNP (a : Model) (lp : PolynomialLP) (hw : Compiler H S a) : InNP (market H S a) :=
  member _ _ (correct a) (guess_size a) lp hw

end
end Equilibrium.Complexity
