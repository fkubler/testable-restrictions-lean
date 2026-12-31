import Equilibrium.UniformDLocal

/-! Uniform four-good design with two agents and unit incomes.
The only permutation in the proof is eliminated from the lookup cells. -/
namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D D.Replication D.RankVerifier

def design (n : ℕ) : Family Bool (Goods n) := fun v c =>
  { D := Date v c
    query := fun t => query (Uniform.order (explicit v c) t)
    T := fun G => Actual G
    idx := fun G => (Uniform.order (explicit v c)).trans (relabel G)
    p := fun G => (synthesize G n).p
    w := fun G => (synthesize G n).w
    m := fun G => (synthesize G n).m
    hp := fun G => (synthesize G n).hp }

theorem faithful (n : ℕ) : Faithful (design n) .general :=
  fun _ _ G => signed_to_general G n

theorem locality (n : ℕ) : LocalFamily (design n) .general := by
  intro v c t G G' h
  obtain ⟨p,w⟩ := local_data G G' n (Uniform.order (explicit v c) t) h
  exact congrArg₂ (fun p w => rowWord true p w (fun _ : Bool => 1)) p w

def cell (n : ℕ) {v c : ℕ} (t : Date v c) : Cell v c where
  address := query t
  out l :=
    let G : Form v c := fun _ _ => l
    rowWord true (priceQ (rankings G) n (atDate G t))
      (stockQ (rankings G) n (atDate G t)) (fun _ : Bool => 1)

theorem cell_lookup (n v c : ℕ) : ((design n v c).lookup .general).cells =
    (explicit v c).items.map (cell n) := by
  rw [← Uniform.order_list (explicit v c),List.map_map]
  rfl

theorem countPT (n : ℕ) {X : Type} {x : X → Word} {v c : X → ℕ} (hv : PN x v) (hc : PN x c) :
    PN x (fun i => Fintype.card (design n (v i) (c i)).D) :=
  datePT hv hc

end
end Equilibrium.Complexity.UniformD
