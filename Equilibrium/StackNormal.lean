import Equilibrium.Attach

/-!
# Normalizing a sequential binary machine into one structured command

Each factor in a composition has its own scratch space. Both factors
use the same input/output tape. The second command reads and updates the
shared tape directly, so composition adds no tape-copying steps.
-/
namespace Equilibrium.Complexity.Stack
variable {I J : Type}

theorem Runs.length_bound {c : Cmd I} {x y : Bank I} {n : ℕ} (h : Runs c x y n) (i : I) :
    (y i).length ≤ (x i).length + n := by
  induction h with
  | step f s => unfold act; cases f (tops s) i <;> simp [Op.act]; omega
  | seq _ _ a b => omega
  | yes _ _ h | no _ _ h => omega
  | stop _ => omega
  | more _ _ _ a b => omega

namespace Shared
variable [DecidableEq I] [DecidableEq J] (i : I) (j : J)

/-- The first bank retains its scratch contents. The second has a private
slot for every secondary tape. Its unused main slot stays empty. -/
def join (x : Bank I) (y : Bank J) : Bank (I ⊕ J)
  | .inl k => if k = i then y j else x k
  | .inr k => if k = j then [] else y k

def view (h : Heads (I ⊕ J)) : Heads J :=
  fun k => if k = j then h (.inl i) else h (.inr k)

def ops (f : J → Op) : I ⊕ J → Op
  | .inl k => if k = i then f j else .keep
  | .inr k => if k = j then .keep else f k

def second : Cmd J → Cmd (I ⊕ J)
  | .step f => .step fun h => ops i j (f (view i j h))
  | .seq a b => .seq (second a) (second b)
  | .branch p a b => .branch (p ∘ view i j) (second a) (second b)
  | .loop p a => .loop (p ∘ view i j) (second a)

variable (x : Bank I)

theorem view_join (y : Bank J) :
    view i j (tops (join i j x y)) = tops y := by
  funext k
  by_cases h : k = j <;> simp [view,tops,join,h]

theorem act_join (f : Heads J → J → Op) (y : Bank J) :
    act (fun h => ops i j (f (view i j h))) (join i j x y) = join i j x (act f y) := by
  funext a
  simp only [act,view_join]
  rcases a with k|k
  · by_cases h : k = i <;> simp [ops,join,h,act,Op.act]
  · by_cases h : k = j <;> simp [ops,join,h,act,Op.act]

theorem second_runs {c : Cmd J} {y z : Bank J} {n : ℕ} (run : Runs c y z n) :
    Runs (second i j c) (join i j x y) (join i j x z) n := by
  induction run with
  | step f y =>
    rw [second,← act_join]
    exact .step _ _
  | seq _ _ a b => exact .seq a b
  | yes p _ a => exact .yes (by simp [view_join,p]) a
  | no p _ a => exact .no (by simp [view_join,p]) a
  | stop p => exact .stop (by simp [view_join,p])
  | more p _ _ a b => exact .more (by simp [view_join,p]) a b

theorem join_init :
    join i j x (init j (x i)) = Sum.elim x (fun _ => []) := by
  funext a
  rcases a with k|k
  · by_cases h : k = i <;> simp [join,init,h]
  · by_cases h : k = j <;> simp [join,init,h]

def compose (p : Cmd I) (q : Cmd J) : Cmd (I ⊕ J) :=
  .seq (extend J p) (second i j q)

theorem compose_runs {p : Cmd I} {q : Cmd J} {w : Word} {y : Bank J} {m n : ℕ}
    (h : Runs p (init i w) x m) (g : Runs q (init j (x i)) y n) :
    Runs (compose i j p q) (init (.inl i) w) (join i j x y) (m+n) := by
  have a := h.extend_right (fun _ : J => [])
  have b := second_runs i j x g
  rw [join_init] at b
  have e : init (Sum.inl i : I ⊕ J) w = Sum.elim (init i w) (fun _ => []) := by
    funext k
    cases k <;> simp [init]
  rw [e]
  exact .seq a b

end Shared

theorem compose_budget {a b c d n k l m : ℕ}
    (hn : n ≤ budget a b l) (hk : k ≤ l + n) (hm : m ≤ budget c d k) :
    n + m ≤ budget (a + c*(a+1)^d) ((b+1)*(d+1)) l := by
  unfold budget at *
  have hl : 0 < l+1 := Nat.succ_pos _
  have small : l+1 ≤ (l+1)^(b+1) := by
    simpa using Nat.pow_le_pow_right hl (by omega : 1 ≤ b+1)
  have first := hn.trans (Nat.mul_le_mul_left a
    (Nat.pow_le_pow_right hl (by omega : b ≤ b+1)))
  have mid : k+1 ≤ (a+1)*(l+1)^(b+1) := by
    rw [Nat.succ_mul]
    omega
  have second := hm.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left mid d))
  rw [mul_pow,← pow_mul,← mul_assoc] at second
  rw [Nat.mul_succ,add_mul]
  exact Nat.add_le_add
    (first.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by omega))))
    (second.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (by omega))))

/-- One command with one polynomial clock suffices for any finite
composition of polynomial-time binary machines. -/
theorem normalize {f : Word → Word} (hf : Poly f) :
    ∃ (I : Type) (_ : Fintype I) (di : DecidableEq I) (i : I) (cmd : Cmd I) (a b : ℕ),
      ∀ w, ∃ t n, Runs cmd (@init I di i w) t n ∧ n ≤ budget a b w.length ∧ t i = f w := by
  induction hf with
  | machine M a b h =>
    refine ⟨Clock.Sim M,inferInstance,inferInstance,.inl 0,Attach.simulate M,2*a,b,fun w => ?_⟩
    have e : init (Sum.inl 0 : Clock.Sim M) w = Clock.config M 0 (init 0 w) := by
      funext j
      cases j <;> simp [Clock.config,Clock.mark,init]
    rw [e]
    simpa only [budget,mul_assoc] using Attach.simulated M (h w)
  | @seq f g _ _ ih jh =>
    obtain ⟨I,fi,di,i,p,a,b,hp⟩ := ih
    obtain ⟨J,fj,dj,j,q,c,d,hq⟩ := jh
    letI : Fintype I := fi
    letI : Fintype J := fj
    letI : DecidableEq I := di
    letI : DecidableEq J := dj
    refine ⟨I ⊕ J,inferInstance,inferInstance,.inl i,Shared.compose i j p q,
      a+c*(a+1)^d,(b+1)*(d+1),fun w => ?_⟩
    obtain ⟨x,n,run,hn,ox⟩ := hp w
    obtain ⟨y,m,go,hm,oy⟩ := hq (x i)
    have hk : (x i).length ≤ w.length+n := by simpa [init] using run.length_bound i
    refine ⟨_,_,Shared.compose_runs i j x run go,compose_budget hn hk hm,?_⟩
    simp [Shared.join,oy,ox]

end Equilibrium.Complexity.Stack

