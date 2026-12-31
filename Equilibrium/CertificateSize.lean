import Equilibrium.Certificates

/-!
# Size of the rational LP submitted by the verifier

One bit is guessed per row, including harmless padding on fixed rows.
Each coefficient and each right hand side is represented by two signed
binary integers. No reduction of fractions is required.
-/
namespace Equilibrium.Certificates

open Fintype
variable {R V H T S : Type}

def Width (d : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ a.natAbs < 2^d ∧ b.natAbs < 2^d ∧ q = (a:ℚ) / b

namespace Width
variable {d n : ℕ} {a b : ℚ}

theorem mono (ha : Width d a) (h : d ≤ n) : Width n a := by
  obtain ⟨u,v,hv,lu,lv,rfl⟩ := ha
  have up : (2:ℕ)^d ≤ 2^n := Nat.pow_le_pow_right (by decide) h
  exact ⟨u,v,hv,lu.trans_le up,lv.trans_le up,rfl⟩

theorem zero (hd : 1 ≤ d) : Width d 0 :=
  mono (a := 0) (d := 1) ⟨0,1,by decide,by decide,by decide,by norm_num⟩ hd

theorem one (hd : 1 ≤ d) : Width d 1 :=
  mono (a := 1) (d := 1) ⟨1,1,by decide,by decide,by decide,by norm_num⟩ hd

private theorem product {x y : ℤ} (hx : x.natAbs < 2^d) (hy : y.natAbs < 2^n) :
    (x*y).natAbs < 2^(d+n) := by
  rw [Int.natAbs_mul,pow_add]
  exact (Nat.mul_le_mul_right _ hx.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left hy (by positivity))

theorem div (ha : Width d a) (hb : Width n b) : Width (d+n) (a/b) := by
  obtain ⟨x,y,hy,lx,ly,rfl⟩ := ha
  obtain ⟨u,v,hv,lu,lv,rfl⟩ := hb
  by_cases hu : u = 0
  · have dn : 1 ≤ n := by
      by_contra! h
      rw [show n = 0 by omega,pow_zero] at lv
      omega
    rw [hu,Int.cast_zero,zero_div,div_zero]
    exact zero (by omega)
  refine ⟨x*v,y*u,mul_ne_zero hy hu,product lx lv,product ly lu,?_⟩
  push_cast
  rw [div_eq_mul_inv _ (_/_), inv_div, div_mul_div_comm]

theorem sub (ha : Width d a) (hb : Width n b) : Width (d+n+1) (a-b) := by
  obtain ⟨x,y,hy,lx,ly,rfl⟩ := ha
  obtain ⟨u,v,hv,lu,lv,rfl⟩ := hb
  have l := product lx lv
  have r := product ly lu
  have q := product ly lv
  refine ⟨x*v-y*u,y*v,mul_ne_zero hy hv,?_,?_,?_⟩
  · have hh := Int.natAbs_add_le (x*v) (-(y*u))
    rw [Int.natAbs_neg] at hh
    rw [sub_eq_add_neg,pow_succ]
    omega
  · rw [pow_succ]; omega
  · have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
    have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv
    push_cast
    field_simp

end Width

def Bounded (d : ℕ) (A : Table R V) :=
  ∀ r b v, Width d ((A r b).left.c v) ∧ Width d ((A r b).right.c v)

def LP.Fits {I J : Type} (P : LP I J) (d : ℕ) :=
  (∀ i j, Width d (P.A i j)) ∧ ∀ i, Width d (P.b i)

theorem compiled_width {A : Table R V} {d : ℕ} (h : Bounded d A) (b : R → Bool) :
    (compile A b).Fits (d+d+1) := by
  have pos : 1 ≤ d+d+1 := by omega
  constructor
  · intro i j
    rcases i with _|⟨r,l⟩
    · simp only [compile]
      split <;> first | exact Width.zero pos | exact Width.one pos
    · obtain ⟨u,v⟩ := h r (b r) j
      simp only [compile,Row.diff]
      split
      · exact u.sub v
      · exact v.sub u
  · intro i
    rcases i with _|⟨r,l⟩
    · exact Width.one pos
    · simp only [compile,Row.rhs]
      split <;> first | exact Width.zero pos | exact Width.one pos


def InputWidth {A B : Type} (d : ℕ) (u : A → B → ℚ) := ∀ a b, Width d (u a b)

theorem InputWidth.mono {A B : Type} {d n : ℕ} {u : A → B → ℚ}
    (hu : InputWidth d u) (h : d ≤ n) : InputWidth n u := fun a b => (hu a b).mono h

variable {p w : T → S → ℚ} {m : H → T → ℚ} {π : T → S → ℚ} {d : ℕ}

private theorem const_width (hd : 1 ≤ d) {q : ℚ} (hq : Width d q) (j : Option (Var H T S)) :
    Width d ((const q).c j) := by
  cases j
  · exact hq
  · exact Width.zero hd

private theorem single_width (hd : 1 ≤ d) {q : ℚ} (hq : Width d q) (i : Var H T S)
    (j : Option (Var H T S)) : Width d ((single i q).c j) := by
  simp only [single]
  split <;> first | exact hq | exact Width.zero hd

private theorem bill_width (hd : 1 ≤ d) (hp : InputWidth d p) (h : H) (t r : T)
    (j : Option (Var H T S)) : Width d ((bill p h t r).c j) := by
  rcases j with _|⟨⟨a,u,i⟩|⟨_,_⟩⟩
  · exact Width.zero hd
  · simp only [bill]
    split_ifs <;> first | exact hp _ _ | exact Width.zero hd
  · exact Width.zero hd

private theorem aggregate_width (hd : 1 ≤ d) (t : T) (i : S)
    (j : Option (Var H T S)) : Width d ((aggregate t i).c j) := by
  rcases j with _|⟨⟨a,u,g⟩|⟨_,_⟩⟩
  · exact Width.zero hd
  · simp only [aggregate]
    split_ifs <;> first | exact Width.one hd | exact Width.zero hd
  · exact Width.zero hd

private theorem base_width (hd : 1 ≤ d) (hp : InputWidth d p) (hw : InputWidth d w)
    {y : Option (H → T → ℚ)} (hy : ∀ a, y = some a → InputWidth d a)
    (r : BaseRows H T S) (j : Option (Var H T S)) :
    Width d ((baseTable p w y r).left.c j) ∧ Width d ((baseTable p w y r).right.c j) := by
  rcases r with a|⟨t,i⟩|⟨h,t⟩
  · exact ⟨const_width hd (Width.zero hd) _,single_width hd (Width.one hd) _ _⟩
  · exact ⟨aggregate_width hd _ _ _,const_width hd (hw _ _) _⟩
  · cases y with
    | none => exact ⟨const_width hd (Width.zero hd) _,const_width hd (Width.zero hd) _⟩
    | some a => exact ⟨bill_width hd hp _ _ _ _,const_width hd (hy a rfl h t) _⟩

theorem general_width (hd : 1 ≤ d) (hp : InputWidth d p) (hw : InputWidth d w)
    (hm : InputWidth d m) (b : GeneralRows H T S → Bool) :
    (compile (generalTable p w m) b).Fits (d+d+1) := by
  apply compiled_width
  intro r l j
  rcases r with a|⟨h,t,s,k⟩
  · exact base_width hd hp hw (y := some m) (by rintro _ h; cases h; exact hm) a j
  · cases k <;> cases l
    all_goals first
      | exact ⟨const_width hd (hm h t) _,bill_width hd hp h t s _⟩
      | exact ⟨single_width hd (Width.one hd) _ _,single_width hd (Width.one hd) _ _⟩

theorem sep_width (hd : 1 ≤ d) (hp : InputWidth d p) (hw : InputWidth d w)
    {y : Option (H → T → ℚ)} (hy : ∀ a, y = some a → InputWidth d a)
    (hπ : InputWidth d π) (eu strict : Bool) (b : SepRows H T S → Bool) :
    (compile (sepTable p w y π eu strict) b).Fits (4*d+1) := by
  rw [show 4*d+1 = d+d+(d+d)+1 by omega]
  apply compiled_width
  have hh : 1 ≤ d+d := by omega
  have up : d ≤ d+d := by omega
  intro r l j
  rcases r with a|a|⟨h,t,i,s,g⟩
  · exact base_width hh (hp.mono up) (hw.mono up) (y := y) (fun u he => (hy u he).mono up) a j
  · exact ⟨const_width hh (Width.zero hh) _,single_width hh (Width.one hh) _ _⟩
  · cases l
    · exact ⟨single_width hh (Width.one hh) _ _,single_width hh (Width.one hh) _ _⟩
    · simp only [sepTable]
      split
      · exact ⟨single_width hh ((hp t i).div (hπ t i)) _ _,
          single_width hh ((hp s g).div (hπ s g)) _ _⟩
      · exact ⟨const_width hh (Width.zero hh) _,const_width hh (Width.zero hh) _⟩


/-- The nonzero denominator is witnessed explicitly.  Each field has one
sign bit and a magnitude in [0,2^d). -/
abbrev Field (d : ℕ) := Bool × Fin (2^d)
abbrev Fraction (d : ℕ) := Field d × Field d

def signed (a : Field d) : ℤ :=
  if a.1 then -(a.2.val : ℤ) else a.2.val

def read (r : Fraction d) : ℚ := (signed r.1 : ℚ) / signed r.2

private theorem field_exists {a : ℤ} (h : a.natAbs < 2^d) :
    ∃ z : Field d, signed z = a := by
  refine ⟨⟨decide (a < 0),⟨a.natAbs,h⟩⟩,?_⟩
  simp only [signed,decide_eq_true_eq]
  split <;> omega

theorem Width.encode {q : ℚ} (hq : Width d q) :
    ∃ z : Fraction d, signed z.2 ≠ 0 ∧ read z = q := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hq
  obtain ⟨u,hu⟩ := field_exists ha
  obtain ⟨v,hv⟩ := field_exists hb'
  exact ⟨⟨u,v⟩,by simp [hv,hb],by simp [read,hu,hv]⟩

/-- One dense augmented matrix including the right hand side. -/
theorem LP.Fits.encode {I J : Type} {P : LP I J} (h : P.Fits d) :
    ∃ z : I → Option J → Fraction d,
      (∀ i j, signed (z i j).2 ≠ 0) ∧ (∀ i j, read (z i (some j)) = P.A i j) ∧
        ∀ i, read (z i none) = P.b i := by
  choose z hz ze using fun i j => (h.1 i j).encode
  choose u hu ue using fun i => (h.2 i).encode
  refine ⟨fun i j => j.elim (u i) (z i),?_,ze,ue⟩
  rintro i (_|j)
  · exact hu i
  · exact hz i j

/-- A packet consists of a Boolean choice vector and one row-major LP,
with dimensions known from the instance. Its fields store unreduced
rational entries. The LP is generated by the verifier. -/
def packetBits (rows vars d : ℕ) :=
  rows + (2*rows+1) * (vars+2) * (2*(d+1))

def generalBits (h t s : ℕ) := h*t*s + t*s + h*t + 2*h*t^2
def sepBits (h t s : ℕ) := h*t*s + t*s + 2*h*t + h*t^2*s^2
def varCount (h t s : ℕ) := h*t*s + h*t

theorem general_size (H T S : Type) [Fintype H] [Fintype T] [Fintype S] :
    card (GeneralRows H T S) = generalBits (card H) (card T) (card S) ∧
    card (Var H T S) = varCount (card H) (card T) (card S) := by
  simp [GeneralRows,BaseRows,Var,generalBits,varCount,card_sum,card_prod]
  constructor <;> ring

theorem sep_size (H T S : Type) [Fintype H] [Fintype T] [Fintype S] :
    card (SepRows H T S) = sepBits (card H) (card T) (card S) ∧
    card (Var H T S) = varCount (card H) (card T) (card S) := by
  simp [SepRows,BaseRows,Var,sepBits,varCount,card_sum,card_prod]
  constructor <;> ring

theorem packet_size (R V : Type) [Fintype R] [Fintype V] (d : ℕ) :
    card R + card (Option (R × Bool)) * card (Option (Option V)) * (2*(d+1)) =
      packetBits (card R) (card V) d := by
  simp [card_prod,card_option,packetBits]
  ring

private theorem sizes {h t s n : ℕ} (hn : 1 ≤ n) (hh : h ≤ n) (ht : t ≤ n) (hs : s ≤ n) :
    generalBits h t s ≤ 5*n^5 ∧ sepBits h t s ≤ 5*n^5 ∧ varCount h t s ≤ 2*n^3 := by
  have n2 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have n3 : n^3 ≤ n^5 := Nat.pow_le_pow_right hn (by decide)
  have n5 := n2.trans n3
  have g : generalBits h t s ≤ n^3 + n^2 + n^2 + 2*n^3 := by
    unfold generalBits
    calc
      _ ≤ n*n*n + n*n + n*n + 2*n*n^2 := by gcongr
      _ = _ := by ring
  have a : sepBits h t s ≤ n^3 + n^2 + 2*n^2 + n^5 := by
    unfold sepBits
    calc
      _ ≤ n*n*n + n*n + 2*n*n + n*n^2*n^2 := by gcongr
      _ = _ := by ring
  have v : varCount h t s ≤ n^3 + n^2 := by
    unfold varCount
    calc
      _ ≤ n*n*n+n*n := by gcongr
      _ = _ := by ring
  omega

theorem polynomial_packet {h t s d n r l : ℕ} (hn : 1 ≤ n) (hh : h ≤ n)
    (ht : t ≤ n) (hs : s ≤ n) (hd : d ≤ n) (hl : l ≤ 4*d+1)
    (hr : r = generalBits h t s ∨ r = sepBits h t s) :
    r ≤ 5*n^5 ∧ packetBits r (varCount h t s) l ≤ 533*n^9 := by
  obtain ⟨g,a,v⟩ := sizes hn hh ht hs
  have r5 : r ≤ 5*n^5 := by rcases hr with rfl|rfl <;> assumption
  have n35 : 1 ≤ n^3 := by exact Nat.one_le_pow _ _ hn
  have n55 : 1 ≤ n^5 := by exact Nat.one_le_pow _ _ hn
  have g1 : 2*r+1 ≤ 11*n^5 := by omega
  have g2 : varCount h t s + 2 ≤ 4*n^3 := by omega
  have g3 : 2*(l+1) ≤ 12*n := by omega
  have r9 : r ≤ 5*n^9 := r5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide)))
  refine ⟨r5,?_⟩
  unfold packetBits
  calc
    _ ≤ 5*n^9 + (11*n^5)*(4*n^3)*(12*n) :=
      Nat.add_le_add r9 (Nat.mul_le_mul (Nat.mul_le_mul g1 g2) g3)
    _ = _ := by ring

end Equilibrium.Certificates
