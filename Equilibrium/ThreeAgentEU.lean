import Equilibrium.ThreeAgents
import Equilibrium.Labels

/-! Appendix J. Construct an optimal allocation with a single Bernoulli index.
This gives a two-way mathematical reduction in the three-consumer case,
even when the receiving model allows general preferences. -/
noncomputable section
namespace Equilibrium.ThreeAgents
open scoped Classical
open CommonBeliefs Labels
variable {X C : Type} (F : Formula X C)
variable (v : X → Bool) (pick : C → Person)

def profile : Lit X C → Profile
  | (.inl x,s) => if v x = s then .t3 else .f
  | (.inr (i,j), true) => if pick i = j then .t5 else .f
  | (.inr (i,j), false) => if pick i = j then .f else
    if v (F i j).1 = (F i j).2 then .tm else .t3

theorem active (l : Lit X C) : profile F v pick l ≠ .inactive := by
  rcases l with ⟨x|⟨i,j⟩,s⟩ <;> cases s <;> simp only [profile] <;> split_ifs <;> decide

def prof (t : Date X C) (h : Person) : Profile :=
  match label F t h with
  | none => .inactive
  | some l => profile F v pick l

def deviation (t : Date X C) (h : Person) := offset (prof F v pick t h) (cl t) false

theorem cleared (works : ∀ i, v (F i (pick i)).1 = (F i (pick i)).2) (t : Date X C) :
    deviation F v pick t 0 + deviation F v pick t 1 + deviation F v pick t 2 = gap t := by
  have h₀ : (0 : Person) ≠ 2 := by decide
  have h₁ : (1 : Person) ≠ 2 := by decide
  have h₂ : (0 : Person) ≠ 1 := by decide
  rcases t with ((x|⟨i,j⟩)|i|⟨i,j⟩)
  · cases h : v x <;> norm_num [h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,deviation, prof, label, profile, h, cl, offset, gap]
  · by_cases h : pick i = j <;> by_cases he : v (F i j).1 = (F i j).2 <;>
      norm_num [h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,deviation,prof,label,profile,h,he,cl,offset,gap]
  · generalize hp : pick i = p
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> decide) with rfl|rfl|rfl <;> norm_num [h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,deviation,prof,label,profile,hp,cl,offset,gap]
  · by_cases h : pick i = j
    · subst j
      norm_num [h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,deviation,prof,label,old,profile,works i,cl,offset,gap]
    · by_cases he : v (F i j).1 = (F i j).2 <;>
        norm_num [h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,deviation,prof,label,old,profile,h,he,cl,offset,gap]

variable (k : Lit X C → ℕ)
def number (t : Date X C) (h : Person) :=
  match label F t h with
  | none => 0
  | some l => k l

def allocation (t : Date X C) (h : Person) : Bundle :=
  qty (number F k t h) (prof F v pick t h) (cl t)

theorem exhaust (t : Date X C) (h : Person) :
    cost t (allocation F v pick k t h) = income F k t h := by
  unfold cost allocation number prof income
  cases hl : label F t h with
  | none => cases hc : cl t <;> norm_num [q,hc,qty,offset]
  | some l =>
    dsimp only
    have hact := active F v pick l
    cases hp : profile F v pick l <;> cases hc : cl t <;>
      norm_num [q,hc,qty,offset,base,hp] <;> first | ring1 | exact (hact hp).elim

theorem firstGood (t : Date X C) (h : Person) :
    allocation F v pick k t h false = start F k t h + deviation F v pick t h := by
  unfold allocation number start deviation qty
  cases label F t h <;> simp [base]

theorem coding (hp : ∀ l, 0 < k l) (inj : Function.Injective k) :
    ∃ P : ℕ → Profile, P 0 = .inactive ∧ (∀ n, 0 < n → P n ≠ .inactive) ∧
      ∀ t h, P (number F k t h) = prof F v pick t h := by
  let P (n : ℕ) := if n = 0 then Profile.inactive else
    if he : ∃ l, k l = n then profile F v pick he.choose else .f
  have p0 : P 0 = .inactive := by simp [P]
  refine ⟨P,p0,?_,?_⟩
  · intro n hn
    simp only [P, if_neg hn.ne']
    split
    · exact active F v pick _
    · decide
  · intro t h
    unfold number prof
    cases label F t h with
    | none => exact p0
    | some l =>
      change P (k l) = profile F v pick l
      have ex : ∃ m, k m = k l := ⟨l,rfl⟩
      simp only [P, if_neg (hp l).ne', dif_pos ex,inj ex.choose_spec]


def pooled (u : ℝ → ℝ) (_h : Person) (x : Bundle) := u (x false) + u (x true)

private theorem addTwo (f : Bool → ℝ) : ∑ b, f b = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp

theorem realization_extras (works : ∀ i, v (F i (pick i)).1 = (F i (pick i)).2)
    (hp : ∀ l, 0 < k l) (inj : Function.Injective k) (L : ℕ) (hl : ∀ l, k l ≤ L)
    {η : ℝ} (he : 0 < η) (he' : 4*η < 1) :
    ∃ u, Bernoulli u ∧ Rational F k (pooled u) ∧
      ∀ c : Bool, Optimal (price c) (fun _ => 1) (extra η c) (fun _ => u) := by
  obtain ⟨P,h0,_,hprof⟩ := coding F v pick k hp inj
  obtain ⟨u,hu,ho,hex⟩ := Labels.index_with_extras P h0 L he he'
  let x := allocation F v pick k
  have pos (t : Date X C) (i : Person) (g : Bool) : 0 < x t i g := by
    unfold x allocation
    rw [← hprof]
    exact positive_qty P h0 _ _ _
  have cost_eq := exhaust F v pick k
  have market (t : Date X C) : x t 0 false + x t 1 false + x t 2 false = W F k t := by
    unfold x W
    rw [firstGood, firstGood, firstGood, ← cleared F v pick works]
    ring
  refine ⟨u,hu,⟨?_,x,⟨fun t i g => (pos t i g).le, cost_eq, market, ?_⟩, ?_⟩,hex⟩
  · intro h a ha b hb gt
    have mem (g : Bool) : b g ∈ Set.Ici (0:ℝ) := (ha g).trans (hb g)
    exact add_lt_add_of_le_of_lt (hu.2.1.monotoneOn (ha false) (mem false) (hb false))
      (hu.2.1 (ha true) (mem true) gt)
  · intro t
    unfold V
    rw [← cost_eq,← cost_eq,← cost_eq,← market]
    unfold cost
    unfold x
    ring
  · intro t i y hy hc
    have hl' : number F k t i ≤ L := by
      unfold number
      cases label F t i
      · exact Nat.zero_le _
      · exact hl _
    have hh := ho (number F k t i) hl' (cl t)
    rw [hprof] at hh
    change Optimal _ _ (x t i) _ at hh
    rw [← cost_eq] at hc
    have cb (b : Bundle) : (∑ g, price (cl t) g * b g) = cost t b := by
      rw [addTwo]
      simp [cost,price,q]
    have he := hh y hy (by rw [cb,cb]; exact hc)
    rw [addTwo,addTwo] at he
    simpa [pooled] using he

private theorem realization (works : ∀ i, v (F i (pick i)).1 = (F i (pick i)).2)
    (hp : ∀ l, 0 < k l) (inj : Function.Injective k) (L : ℕ) (hl : ∀ l, k l ≤ L) :
    ∃ u, Bernoulli u ∧ Rational F k (pooled u) := by
  obtain ⟨u,hu,hr,_⟩ := realization_extras F v pick k works hp inj L hl
    (η := 1/100) (by norm_num) (by norm_num)
  exact ⟨u,hu,hr⟩

variable [Fintype X] [Fintype C]
def code (l : Lit X C) := (Fintype.equivFin (Lit X C) l).val + 1

theorem code_bound (l : Lit X C) : code l ≤ Fintype.card (Lit X C) :=
  (Fintype.equivFin (Lit X C) l).isLt

/-- A signed formula is satisfiable exactly when a single strictly concave
index works across the three people, the two goods and all dates. Equal
probability weights are scaled from (1/2,1/2) to (1,1). -/
theorem signed_to_common :
    Satisfiable F ↔ ∃ u, Bernoulli u ∧ Rational F code (pooled u) := by
  constructor
  · rintro ⟨v,hv⟩
    choose j hj using hv
    refine realization F v j code hj (fun _ => Nat.succ_pos _) ?_ _ code_bound
    intro x y he
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj he))
  · rintro ⟨_,_,h⟩
    exact extract F code h

/-- The receiving class may be enlarged. In particular impossibility
survives allowing arbitrary consumer-specific increasing preferences. -/
theorem signed_to_general :
    Satisfiable F ↔ ∃ U, Rational F code U := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := (signed_to_common F).mp h
    exact ⟨pooled u,hu⟩
  · rintro ⟨U,h⟩
    exact extract F code h

end Equilibrium.ThreeAgents
