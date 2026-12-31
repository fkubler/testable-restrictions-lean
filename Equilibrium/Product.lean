import Equilibrium.StackNormal
import Equilibrium.Attach
/-! Closure of the given binary machine model under simultaneous output.
An untouched prefix is stored on a private stack during a simulation. -/
namespace Equilibrium.Complexity
open Stack
namespace Stack.Attach
variable {I : Type} [DecidableEq I] (i : I) (s : Bank I)

def saveLeft := Cmd.seq
  (.loop (pred i) (step i (fun _ _ _ => (.pop,.keep,.push true))))
  (.seq (step i (fun _ _ _ => (.pop,.keep,.keep)))
   (.loop (fun h => (h (.inr true)).isSome) (step i
    (fun b _ _ => (.pop,.push (b.getD false),.pop)))))

theorem saveLeft_ok (x y : Word) :
    Runs (saveLeft i) (bank i s (pair x y) [] []) (bank i s y x.reverse []) (4*x.length+3) := by
  have count (n : ℕ) (u v : Word) :
      Runs (.loop (pred i) (step i (fun _ _ _ => (.pop,.keep,.push true))))
        (bank i s (unary n ++ u) [] v)
        (bank i s (false::u) [] (List.replicate n true ++ v)) (2*n+1) := by
    induction n generalizing v with
    | zero => exact .stop (by simp [pred,tops,bank,unary])
    | succ n ih =>
      rw [show unary (n+1) = true::unary n by simp [unary,List.replicate_succ],
        List.cons_append,show 2*(n+1)+1 = 1+1+(2*n+1) by omega,
        List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
      exact .more (by simp [pred,tops,bank]) (step_ok i s _ _ _ _) (ih _)
  have read (x v : Word) :
      Runs (.loop (fun h => (h (.inr true)).isSome)
          (step i (fun b _ _ => (.pop,.push (b.getD false),.pop))))
        (bank i s (x++y) v (List.replicate x.length true))
        (bank i s y (x.reverse++v) []) (2*x.length+1) := by
    induction x generalizing v with
    | nil => exact .stop rfl
    | cons b x ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.replicate_succ,List.cons_append,show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
      exact .more rfl (step_ok i s _ _ _ _) (ih _)
  have a := count x.length (x++y) []
  have b := read x []
  simp only [List.append_nil] at a b
  rw [pair,List.append_assoc,show 4*x.length+3 = (2*x.length+1)+(1+(2*x.length+1)) by omega]
  exact .seq a (.seq (step_ok i s _ _ _ _) b)

def aside (g : Cmd I) := Cmd.seq (saveLeft i) (.seq (extend Bool g) (finish i))

theorem aside_ok {g : Cmd I} {w : Word} {r : Bank I} {n : ℕ} (x : Word)
    (h : Runs g (init i w) r n) :
    Runs (aside i g) (init (.inl i) (pair x w)) (bank i r (pair x (r i)) [] [])
      (4*x.length+3+(n+(4*x.length+3))) := by
  have mid := h.extend_right (extra x.reverse [])
  rw [merge_bank i,merge_bank i,show init i w i = w by simp [init]] at mid
  rw [init_bank i w]
  exact .seq (saveLeft_ok i _ _ _) (.seq mid (finish_ok i r (r i) x))

def dup := Cmd.seq (.loop (fun h => (h (.inl i)).isSome) (step i shift))
  (.seq (restore i) (finish i))

theorem dup_ok (w : Word) :
    Runs (dup i) (init (.inl i) w) (bank i (init i []) (pair w w) [] []) (8*w.length+5) := by
  let t := init i []
  have h (x y z : Word) :
      Runs (.loop (fun h => (h (.inl i)).isSome) (step i shift))
        (bank i t x y z) (bank i t [] (x.reverse++y) (x.reverse++z)) (2*x.length+1) := by
    induction x generalizing y z with
    | nil => exact .stop (by simp [tops,bank])
    | cons b x ih =>
      rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
        List.singleton_append,List.length_cons,show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
      exact .more (by simp [tops,bank]) (step_ok i t _ _ _ _) (ih _ _)
  have a := h w [] []
  have b := restore_ok i t [] w.reverse w.reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b
  rw [init_bank i [],show 8*w.length+5 = 2*w.length+1+(2*w.length+1+(4*w.length+3)) by omega]
  exact .seq a (.seq b (finish_ok _ _ _ _))


def shiftZ : Action := fun b _ _ => (.pop,.keep,.push (b.getD false))
def intoZ := Cmd.loop (fun h => (h (.inl i)).isSome) (step i shiftZ)
def unX : Action := fun _ b _ => (.push (b.getD false),.pop,.keep)
def backX := Cmd.loop (fun h => (h (.inr false)).isSome) (step i unX)
def unZ : Action := fun _ _ b => (.push (b.getD false),.push true,.pop)
def backZ := Cmd.loop (fun h => (h (.inr true)).isSome) (step i unZ)

theorem z_ok (x y z : Word) :
    Runs (intoZ i) (bank i s x y z) (bank i s [] y (x.reverse++z)) (2*x.length+1) := by
  induction x generalizing z with
  | nil => exact .stop (by simp [tops,bank])
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more (by simp [tops,bank]) (step_ok i s _ _ _ _) (ih _)

theorem x_ok (x y z : Word) :
    Runs (backX i) (bank i s x y z) (bank i s (y.reverse++x) [] z) (2*y.length+1) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b y ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(y.length+1)+1 = 1+1+(2*y.length+1) by omega]
    exact .more rfl (step_ok i s _ _ _ _) (ih _)

theorem bz_ok (x y z : Word) :
    Runs (backZ i) (bank i s x y z) (bank i s (z.reverse++x) (List.replicate z.length true++y) [])
      (2*z.length+1) := by
  induction z generalizing x y with
  | nil => exact .stop rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(z.length+1)+1 = 1+1+(2*z.length+1) by omega,
      List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    exact .more rfl (step_ok i s _ _ _ _) (ih _ _)

def exchange := Cmd.seq (saveLeft i) (.seq (intoZ i) (.seq (backX i)
  (.seq (backZ i) (.seq (step i delim) (backX i)))))

theorem exchange_ok (x y : Word) :
    Runs (exchange i) (init (.inl i) (pair x y)) (bank i (init i []) (pair y x) [] [])
      (6*x.length+6*y.length+8) := by
  let t := init i []
  have a := z_ok i t y x.reverse []
  have b := x_ok i t [] x.reverse y.reverse
  have g := bz_ok i t x [] y.reverse
  have h := x_ok i t (false::(y++x)) (List.replicate y.length true) []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.reverse_replicate,
    List.length_replicate] at a b g h
  rw [init_bank i [],show 6*x.length+6*y.length+8 =
    4*x.length+3+(2*y.length+1+(2*x.length+1+(2*y.length+1+(1+(2*y.length+1))))) by omega]
  have e : pair y x = List.replicate y.length true ++ false::(y++x) := by simp [pair,unary]
  rw [e]
  exact .seq (saveLeft_ok _ _ _ _) (.seq a (.seq b (.seq g (.seq (step_ok _ _ _ _ _ _) h))))

end Stack.Attach
open Stack.Attach


theorem poly_keep {f : Word → Word} (hf : Poly f) :
    ∃ g, Poly g ∧ ∀ x w, g (pair x w) = pair x (f w) := by
  obtain ⟨I,fi,di,i,c,a,b,h⟩ := normalize hf
  letI : Fintype I := fi
  letI : DecidableEq I := di
  obtain ⟨g,hg,e⟩ := compilePartial (.inl i) (aside i c) (a+8) (b+1)
  refine ⟨g,hg,fun x w => ?_⟩
  obtain ⟨t,n,ht,hn,et⟩ := h w
  have bd : 4*x.length+3+(n+(4*x.length+3)) ≤ budget (a+8) (b+1) (pair x w).length := by
    have u : w.length+1 ≤ (pair x w).length+1 := by simp [pair]; omega
    have v : x.length+1 ≤ (pair x w).length+1 := by simp [pair]; omega
    have ep := (Nat.pow_le_pow_left u b).trans (Nat.pow_le_pow_right (by omega) (by omega : b ≤ b+1))
    have ek : (pair x w).length+1 ≤ ((pair x w).length+1)^(b+1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < (pair x w).length+1) (by omega : 1 ≤ b+1)
    unfold budget at *
    rw [add_mul]
    have := Nat.mul_le_mul_left a ep
    omega
  rw [e _ _ _ (aside_ok i x ht) bd]
  simp [bank,et]

theorem poly_swap :
    ∃ g, Poly g ∧ ∀ x w, g (pair x w) = pair w x := by
  obtain ⟨g,hg,e⟩ := compilePartial (.inl ()) (exchange ()) 8 1
  refine ⟨g,hg,fun x w => ?_⟩
  rw [e _ _ _ (exchange_ok () x w) (by simp [budget,pair]; omega)]
  rfl

theorem poly_dup : Poly (fun x => pair x x) := by
  obtain ⟨g,hg,e⟩ := compilePartial (.inl ()) (dup ()) 8 1
  have eq : g = fun x => pair x x := by
    funext w
    rw [e _ _ _ (dup_ok () w) (by simp [budget]; omega)]
    rfl
  exact eq ▸ hg

end Equilibrium.Complexity

namespace Equilibrium.Complexity
universe u v
def PT {X : Type u} (x f : X → Word) := ∃ g, Poly g ∧ ∀ i, g (x i) = f i
def PN {X : Type u} (x : X → Word) (f : X → ℕ) := PT x (fun i => unary (f i))
def PB {X : Type u} (x : X → Word) (f : X → Bool) := PT x (fun i => [f i])
namespace PT
variable {X : Type u} {Y : Type v} {x f g : X → Word}

theorem pull (h : PT x f) (j : Y → X) : PT (fun i => x (j i)) (fun i => f (j i)) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,fun _ => e _⟩

theorem trans (h : PT x f) (k : PT f g) : PT x g := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := k
  exact ⟨_,.seq hp hq,fun i => by simp only [Function.comp_apply,e,d]⟩

theorem changeOut (h : PT x f) (e : ∀ i, f i = g i) : PT x g := funext e ▸ h

theorem both (h : PT x f) (k : PT x g) : PT x (fun i => pair (f i) (g i)) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := k
  obtain ⟨_,a,ha⟩ := poly_keep hp
  obtain ⟨_,b,hb⟩ := poly_keep hq
  obtain ⟨_,r,hr⟩ := poly_swap
  exact ⟨_,.seq poly_dup (.seq a (.seq r b)),fun _ => by simp only [Function.comp_apply,ha,hb,hr,e,d]⟩

end PT
end Equilibrium.Complexity
