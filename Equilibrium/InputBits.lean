import Equilibrium.Encoding
import Equilibrium.FieldProgram

/-!
# Bit bounds in terms of encoded sample length

The input has a unary dimension header and self-delimited binary rationals.
Both the number of choices and the length of the dense LP sent to the
solver are bounded by polynomials in the actual number of input bits.
-/
namespace Equilibrium.Complexity
noncomputable section
open Certificates Fintype
open scoped Classical
variable {H S I : Type}

theorem field_width (q : ℚ) : Width (field q).length q := by
  have digit (x : ℕ) : x < 2^(x.log2+1) := by
    by_cases h : x = 0
    · simp [h]
    exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  have dn := q.den_pos
  refine ⟨q.num,q.den,by exact_mod_cast dn.ne',?_,?_,?_⟩
  · apply (digit _).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp [field,pair,unary,digits]
    omega
  · rw [Int.natAbs_natCast]
    apply (digit _).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp [field,pair,unary,digits]
    omega
  · simpa using (Rat.num_div_den q).symm

theorem part {w : Word} {l : List Word} (h : w ∈ l) : w.length ≤ l.flatten.length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

theorem part_vector [Fintype I] (f : I → Word) (i : I) :
    (f i).length ≤ (vector f).length := by
  apply part
  exact List.mem_ofFn.mpr ⟨equivFin I i,by simp⟩

variable [Fintype H] [Fintype S]
def N (a : Model) (x : Sample H S) := (Sample.code a x).length+1

theorem dims (a : Model) (x : Sample H S) :
    card H + card S + card x.T + 1 ≤ N a x := by
  simp only [N,Sample.code,header,unary,List.length_append,List.length_replicate]
  omega

theorem input (a : Model) (x : Sample H S) :
    InputWidth (N a x) x.p ∧ InputWidth (N a x) x.w ∧
    (a.observed = true → InputWidth (N a x) x.m) := by
  have he (t : x.T) : (x.row a t).length ≤ N a x := by
    have h := part (List.mem_map.mpr ⟨t,x.covers t,rfl⟩ :
      x.row a t ∈ x.order.map (x.row a))
    unfold N Sample.code
    rw [List.length_append]
    omega
  have h (t : x.T) (i : S) :
      (field (x.p t i)).length + (field (x.w t i)).length ≤ N a x := by
    have z := part_vector (fun i => field (x.p t i) ++ field (x.w t i)) i
    rw [List.length_append] at z
    apply z.trans
    exact (Nat.le_add_right _ _).trans (by
      have := he t
      simp only [Sample.row,rowWord,List.length_append] at this
      exact this)
  refine ⟨fun t i => (field_width _).mono ((Nat.le_add_right _ _).trans (h t i)),
    fun t i => (field_width _).mono ((Nat.le_add_left _ _).trans (h t i)),?_⟩
  intro o j t
  have ht := he t
  simp only [Sample.row,rowWord,o,if_true,List.length_append] at ht
  exact (field_width _).mono ((part_vector (fun h => field (x.m h t)) j).trans
    ((Nat.le_add_left _ _).trans ht))

theorem wgt (a : Model) (x : Sample H S) (eu : Bool) (i : S) :
    Width (N a x) (weight S eu i) := by
  have h := dims a x
  have hn : 1 ≤ N a x := by omega
  by_cases z : card S = 0
  · exact False.elim ((card_pos_iff.mpr (Nonempty.intro i)).ne' z)
  cases eu
  · exact Width.one hn
  · refine ⟨1,card S,by exact_mod_cast z,?_,?_,?_⟩
    · simp
      omega
    · rw [Int.natAbs_natCast]
      exact lt_of_le_of_lt (by omega : card S ≤ N a x) Nat.lt_two_pow_self
    · simp [weight]


theorem widths (a : Model) (x : Sample H S) (b : (test a x).R → Bool) :
    (compile (test a x).A b).Fits (4*N a x+1) := by
  obtain ⟨p,w,m⟩ := input a x
  have hn : 1 ≤ N a x := Nat.succ_pos _
  cases a with
  | general =>
    have h := general_width hn p w (m rfl) b
    have e : N .general x + N .general x + 1 ≤ 4*N .general x + 1 := by omega
    exact ⟨fun i j => (h.1 i j).mono e,fun i => (h.2 i).mono e⟩
  | separable eu strict =>
    exact sep_width hn p w (y := some x.m) (π := fun _ => weight S eu)
      (by rintro _ h; cases h; exact m rfl) (fun _ => wgt _ x eu) eu strict b
  | hidden =>
    exact sep_width hn p w (H := H) (y := none) (π := fun _ => weight S true)
      (by simp) (fun _ => wgt _ x true) true true b

def lpLimit (n : ℕ) :=
  let r := 5*n^5*2+1
  let l := 2*n^3+1
  let d := 4*n+1
  r+1+(l+1)+r*((4*d+7)+l*(4*d+7))

theorem variable_bound (a : Model) (x : Sample H S) :
    card (test a x).V ≤ 2*(N a x)^3 := by
  have e : card (test a x).V = varCount (card H) (card x.T) (card S) := by
    cases a <;> exact (general_size H x.T S).2
  rw [e]
  have z := dims a x
  have hh : card H ≤ N a x := by omega
  have hs : card S ≤ N a x := by omega
  have ht : card x.T ≤ N a x := by omega
  have hn : 1 ≤ N a x := by omega
  have h2 := Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)
  unfold varCount
  calc
    _ ≤ N a x*N a x*N a x + N a x*N a x := by gcongr
    _ = (N a x)^3 + (N a x)^2 := by ring
    _ ≤ _ := by omega

theorem bit_bounds (a : Model) (x : Sample H S) (b : (test a x).R → Bool) :
    card (test a x).R ≤ 5*(N a x)^5 ∧
    (lpWord (compile (test a x).A b)).length ≤ lpLimit (N a x) := by
  have h : card (test a x).R ≤ 5*(N a x)^5 := guess_size a x
  refine ⟨h,(matrix_length (widths a x b)).trans ?_⟩
  simp only [card_option,card_prod,card_bool,lpLimit]
  have := variable_bound a x
  gcongr

end
end Equilibrium.Complexity
