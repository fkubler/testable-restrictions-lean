import Equilibrium.UniformOrder
import Equilibrium.SeparableLocal

/-! Explicit coding of all dates and sector powers in Appendix K.
Each exponent uses only addition, projection and multiplication by a
fixed nonnegative integer. The scales are powers of two. -/
namespace Equilibrium.Complexity.UniformK
open Reductions K MatrixOrder
open scoped Classical
set_option linter.constructorNameAsVariable false
noncomputable section

abbrev Atom (v c : ℕ) := Reduction.Atom (Idx v) (Idx c)
abbrev Var (v c : ℕ) := Reduction.Copy (Idx v) (Idx c)
abbrev Clause (v c : ℕ) := Reduction.Row (Idx v) (Idx c)
abbrev Day (v c : ℕ) := Node (Var v c) (Clause v c)
abbrev Key (v c : ℕ) := NodeCode (Var v c) (Clause v c)
abbrev Label (v c : ℕ) := Sector (Var v c) (Clause v c)
variable {v c : ℕ}

def atom : Atom v c → ℕ
  | none => 0
  | some (.inl i) => 2*i.val+1
  | some (.inr i) => 2*i.val+2

def vr (x : Var v c) := 2*atom x.1 + (if x.2 then 1 else 0)

def cr : Clause v c → ℕ
  | .inl (i,b) => 4*i.val + (if b then 2 else 0)
  | .inr a => 2*atom a+1

private theorem atom_inj : Function.Injective (atom (v:=v) (c:=c)) := by
  rintro (_|i|i) (_|j|j) e <;> simp only [atom] at e <;>
    first | rfl | omega | simp only [Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]; omega

private theorem vr_inj : Function.Injective (vr (v:=v) (c:=c)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  cases a <;> cases b <;> simp only [vr,Bool.false_eq_true,if_false,if_true] at e
  all_goals first | omega | exact Prod.ext (atom_inj (by change atom i = atom j; omega)) rfl

private theorem cr_inj : Function.Injective (cr (v:=v) (c:=c)) := by
  rintro (⟨i,a⟩|i) (⟨j,b⟩|j) e
  · cases a <;> cases b <;> simp only [cr,Bool.false_eq_true,if_false,if_true] at e
    all_goals first | omega | exact congrArg Sum.inl (Prod.ext (Fin.ext (by change i.val = j.val; omega)) rfl)
  · simp only [cr] at e; split at e <;> omega
  · simp only [cr] at e; split at e <;> omega
  · exact congrArg Sum.inr (atom_inj (by simp only [cr] at e; omega))

def auxNum : Aux → ℕ
  | .u23 => 0 | .u32 => 1 | .u45 => 2 | .u54 => 3
def pairNum : Pair → ℕ
  | .m1 => 0 | .m2 => 1 | .m3 => 2 | .m4 => 3 | .m5 => 4

def number : Label v c → ℕ
  | .u i j => 32 * cr i + tag j
  | .auxU x a => 32 * vr x + 3 + auxNum a
  | .e x p => 32 * vr x + 7 + pairNum p
  | .g x p => 32 * vr x + 12 + pairNum p
  | .spare x p => 32 * vr x + 17 + pairNum p

private theorem pt (a : Pos) : tag a < 3 := by cases a <;> decide
private theorem pa (a : Aux) : auxNum a < 4 := by cases a <;> decide
private theorem pp (a : Pair) : pairNum a < 5 := by cases a <;> decide

theorem number_inj : Function.Injective (number (v:=v) (c:=c)) := by
  have ti : Function.Injective tag := by intro a b; cases a <;> cases b <;> decide
  have ai : Function.Injective auxNum := by intro a b; cases a <;> cases b <;> decide
  have pi : Function.Injective pairNum := by intro a b; cases a <;> cases b <;> decide
  intro x y e
  cases x <;> cases y <;> rename_i a p b q <;> simp only [number] at e
  all_goals
    first | have ep := pt p | have ep := pa p | have ep := pp p
    first | have eq := pt q | have eq := pa q | have eq := pp q
    try omega
  all_goals congr 1
  all_goals first | apply cr_inj; omega | apply vr_inj; omega |
                    apply ti; omega | apply ai; omega | apply pi; omega

def cap (v c : ℕ) := 32 * (4*(v+c+3))
private theorem atom_lt (a : Atom v c) : atom a ≤ 2*(v+c+1) := by
  rcases a with _|i|i <;> simp only [atom] <;> omega
private theorem vr_lt (x : Var v c) : vr x < 4*(v+c+3) := by
  have := atom_lt x.1
  unfold vr; split <;> omega
private theorem cr_lt (x : Clause v c) : cr x < 4*(v+c+3) := by
  rcases x with ⟨i,b⟩|a
  · simp only [cr]; split <;> omega
  · have := atom_lt a; simp only [cr]; omega

theorem number_lt (g : Label v c) : number g < cap v c := by
  cases g <;> rename_i a p <;> simp only [number,cap]
  all_goals
    first | have ep := pt p | have ep := pa p | have ep := pp p
    first | have h := cr_lt a | have h := vr_lt a
    omega

def scale (g : Label v c) : ℝ := 2^(10*number g)
def ceiling (v c : ℕ) : ℝ := 2^(10*cap v c)

theorem power_gap {m n : ℕ} (h : m < n) :
    1000*(2:ℝ)^(10*m) ≤ 2^(10*n) := by
  calc
    _ ≤ 2^10 * (2:ℝ)^(10*m) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem separated : K.separated (scale (v:=v) (c:=c)) := by
  intro g h ne
  rcases Nat.lt_or_gt_of_ne (show number g ≠ number h from fun e => ne (number_inj e)) with e|e
  · exact .inl (power_gap e)
  · exact .inr (power_gap e)

theorem upper (g : Label v c) : 1000*scale g ≤ ceiling v c := power_gap (number_lt g)
theorem scale_pos (g : Label v c) : 0 < scale g := by unfold scale; positivity
theorem ceiling_pos (v c : ℕ) : 0 < ceiling v c := by unfold ceiling; positivity


def toCode : Day v c → Key v c
  | .anchor x p => .inl (x,.inl p)
  | .bridge x s => .inl (x,.inr (.inl s))
  | .aux x s => .inl (x,.inr (.inr (s,false)))
  | .mate x s => .inl (x,.inr (.inr (s,true)))
  | .occ i j => .inr (i,j,false)
  | .partner i j => .inr (i,j,true)

def node (v c : ℕ) : Key v c ≃ Day v c where
  toFun := fromCode
  invFun := toCode
  left_inv := by
    rintro (⟨x,p|s|⟨a,_|_⟩⟩|⟨i,j,_|_⟩) <;> rfl
  right_inv := by intro t; cases t <;> rfl

def atomList (v c : ℕ) : Listing (Atom v c) :=
  ((finList (v+1)).sum (finList (c+1))).opt

def varList (v c : ℕ) : Listing (Var v c) :=
  (atomList v c).prod Listing.bool

def clauseList (v c : ℕ) : Listing (Clause v c) :=
  ((finList (c+1)).prod Listing.bool).sum (atomList v c)

def leftList := Uniform.orig (Pair ⊕ Bridge ⊕ (Aux × Bool))
def rightList := Uniform.orig (Pos × Bool)

def explicit (v c : ℕ) : Listing (Key v c) :=
  ((varList v c).prod leftList).sum ((clauseList v c).prod rightList)

def chart (t : Day v c) (i : Pos) :=
  good (sector (fun _ _ => (none,false)) t i)

def place (t : Day v c) (i : Pos) : Pos :=
  if chart t .a = i then .a else if chart t .b = i then .b else .c

theorem chart_eq (G : Form v c) (t : Day v c) (i : Pos) :
    chart t i = physical (Reduction.mono G) t i := by
  cases t <;> cases i <;> rfl

theorem place_eq (G : Form v c) (t : Day v c) (i : Pos) :
    place t i = (physical (Reduction.mono G) t).symm i := by
  obtain ⟨j,rfl⟩ := (physical (Reduction.mono G) t).surjective i
  unfold place
  rw [chart_eq G,chart_eq G,Equiv.symm_apply_apply]
  cases j <;> simp

end
end Equilibrium.Complexity.UniformK

