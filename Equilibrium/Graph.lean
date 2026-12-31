import Equilibrium.Base

/-! Section 3.3 and Appendix C. Logical correctness of the graph and of the
midpoint reconstruction. We use the transitive closure of each local ordering
chain as a convenience. This specification is independent of the sorting
implementation. -/

noncomputable section
namespace Equilibrium
open scoped Classical

structure Bound (T : Type*) where
  date : T
  cut : ℝ
  strict : Bool

variable {T : Type*}

def Bound.atValue (a : Bound T) (z : ℝ) : Prop :=
  a.cut < z ∨ (a.cut = z ∧ a.strict = false)

def Bound.holds (a : Bound T) (u : T → ℝ) : Prop := a.atValue (u a.date)

@[simp] theorem weakHolds (i : T) (c : ℝ) (u : T → ℝ) :
    (Bound.mk i c false).holds u ↔ c ≤ u i := by
  simp [Bound.holds, Bound.atValue, le_iff_lt_or_eq]

@[simp] theorem strictHolds (i : T) (c : ℝ) (u : T → ℝ) :
    (Bound.mk i c true).holds u ↔ c < u i := by simp [Bound.holds, Bound.atValue]

def Bound.forces (a b : Bound T) : Prop :=
  a.date = b.date ∧
  (b.cut < a.cut ∨ (b.cut = a.cut ∧ (a.strict = true ∨ b.strict = false)))

theorem Bound.implies {a b : Bound T} {u : T → ℝ}
    (h : a.forces b) (ha : a.holds u) : b.holds u := by
  rcases h with ⟨hd,hc⟩
  unfold holds at *
  rw [← hd]
  rcases ha with h|⟨he,hf⟩
  · exact Or.inl (lt_of_le_of_lt (by rcases hc with h'|h'; exact h'.le; exact h'.1.le) h)
  rcases hc with h'|⟨h',hk⟩
  · exact Or.inl (h'.trans_eq he)
  · exact Or.inr ⟨h'.trans he, hk.resolve_left (by simp [hf])⟩

structure System (T : Type*) where
  lo : T → ℝ
  hi : T → ℝ
  arcs : Finset (Bound T × Bound T)

namespace System
variable [Fintype T] (G : System T)
def start (t : T) : Bound T := ⟨t, G.lo t, false⟩
def stop (t : T) : Bound T := ⟨t, G.hi t, true⟩

def vertices : Finset (Bound T) :=
  Finset.univ.image G.start ∪ Finset.univ.image G.stop ∪
    G.arcs.image Prod.fst ∪ G.arcs.image Prod.snd

theorem memStart (i : T) : G.start i ∈ G.vertices := by
  simp only [vertices, Finset.mem_union]
  exact .inl (.inl (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem memStop (i : T) : G.stop i ∈ G.vertices := by
  simp only [vertices, Finset.mem_union]
  exact .inl (.inl (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem memArc {a b : Bound T} (h : (a,b) ∈ G.arcs) : a ∈ G.vertices ∧ b ∈ G.vertices := by
  simp only [vertices, Finset.mem_union]
  exact ⟨.inl (.inr (Finset.mem_image_of_mem Prod.fst h)), .inr (Finset.mem_image_of_mem Prod.snd h)⟩

def edge (a b : Bound T) : Prop :=
  a ∈ G.vertices ∧ b ∈ G.vertices ∧ ((a,b) ∈ G.arcs ∨ a.forces b)

def marked (a : Bound T) : Prop :=
  ∃ t, Relation.ReflTransGen G.edge (G.start t) a

def accepts : Prop := ∀ t, ¬ G.marked (G.stop t)

def models (u : T → ℝ) : Prop :=
  (∀ t, G.lo t ≤ u t ∧ u t ≤ G.hi t) ∧
  ∀ a b, (a,b) ∈ G.arcs → a.holds u → b.holds u

theorem sound {u : T → ℝ} (hu : G.models u) {a : Bound T} (ha : G.marked a) :
    a.holds u := by
  obtain ⟨t,ht⟩ := ha
  induction ht with
  | refl => exact (weakHolds _ _ _).mpr (hu.1 t).1
  | tail _ h ih =>
    rcases h.2.2 with he | ho
    · exact hu.2 _ _ he ih
    · exact Bound.implies ho ih

theorem startMarked (i : T) : G.marked (G.start i) := ⟨i, .refl⟩

theorem propagate {a b : Bound T} (ha : G.marked a) (he : G.edge a b) : G.marked b := by
  obtain ⟨t,ht⟩ := ha
  exact ⟨t,ht.tail he⟩

theorem separated {a b : Bound T} (ha : a ∈ G.vertices) (hb : b ∈ G.vertices)
    (hd : a.date = b.date) (hm : G.marked a) (hu : ¬ G.marked b) :
    a.cut < b.cut ∨ (a.cut = b.cut ∧ a.strict = false ∧ b.strict = true) := by
  have hn : ¬ a.forces b := fun h => hu (G.propagate hm ⟨ha,hb,.inr h⟩)
  rcases lt_trichotomy a.cut b.cut with h|h|h
  · exact .inl h
  · right
    have hh : ¬(a.strict = true ∨ b.strict = false) := fun hf => hn ⟨hd,.inr ⟨h.symm,hf⟩⟩
    exact ⟨h,by cases hs : a.strict <;> simp_all,by cases hs : b.strict <;> simp_all⟩
  · exact (hn ⟨hd,.inl h⟩).elim


/-- For each date, the midpoint between the largest marked cut and smallest
unmarked cut realizes precisely the marked truth values, including equal cuts. -/
theorem midpoint (ok : G.accepts) (t : T) :
    ∃ z : ℝ, ∀ b ∈ G.vertices, b.date = t → (b.atValue z ↔ G.marked b) := by
  let L := G.vertices.filter (fun a => a.date = t ∧ G.marked a)
  let U := G.vertices.filter (fun a => a.date = t ∧ ¬ G.marked a)
  have hl : L.Nonempty :=
    ⟨G.start t, Finset.mem_filter.mpr ⟨G.memStart t,rfl,G.startMarked t⟩⟩
  have hu : U.Nonempty :=
    ⟨G.stop t, Finset.mem_filter.mpr ⟨G.memStop t,rfl,ok t⟩⟩
  obtain ⟨a,hal,ha⟩ := L.exists_max_image Bound.cut hl
  obtain ⟨d,hdu,hd⟩ := U.exists_min_image Bound.cut hu
  obtain ⟨av,at',am⟩ := Finset.mem_filter.mp hal
  obtain ⟨dv,dt,du⟩ := Finset.mem_filter.mp hdu
  have had := G.separated av dv (at'.trans dt.symm) am du
  have had' : a.cut ≤ d.cut := had.elim le_of_lt (fun h => h.1.le)
  refine ⟨(a.cut + d.cut)/2, ?_⟩
  intro b bv bt
  constructor
  · intro hb
    by_contra h
    have hc := hd b (Finset.mem_filter.mpr ⟨bv,bt,h⟩)
    rcases hb with hh|⟨he,hf⟩
    · linarith
    rcases G.separated av bv (at'.trans bt.symm) am h with hh|h'
    · linarith
    · simp [hf] at h'
  · intro hb
    have hc := ha b (Finset.mem_filter.mpr ⟨bv,bt,hb⟩)
    rcases G.separated bv dv (bt.trans dt.symm) hb du with hh|h'
    · left; linarith
    · right; exact ⟨by linarith [h'.1], h'.2.1⟩

theorem correct : G.accepts ↔ ∃ u, G.models u := by
  constructor
  · intro h
    choose u hu using G.midpoint h
    have spec (a : Bound T) (ha : a ∈ G.vertices) : a.holds u ↔ G.marked a :=
      hu a.date a ha rfl
    refine ⟨u, fun t => ⟨?_,?_⟩, ?_⟩
    · exact (weakHolds _ _ u).mp ((spec _ (G.memStart t)).mpr (G.startMarked t))
    · exact le_of_not_gt (fun he => h t ((spec _ (G.memStop t)).mp ((strictHolds _ _ u).mpr he)))
    · intro a b hab ha
      obtain ⟨av,bv⟩ := G.memArc hab
      exact (spec b bv).mpr (G.propagate ((spec a av).mp ha) ⟨av,bv,.inl hab⟩)
  · rintro ⟨u,hu⟩ t ht
    exact not_lt_of_ge (hu.1 t).2 ((strictHolds _ _ u).mp (G.sound hu ht))

end System
end Equilibrium
