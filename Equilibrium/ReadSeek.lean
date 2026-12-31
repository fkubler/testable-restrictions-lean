import Equilibrium.ReadIndex

namespace Equilibrium.Complexity.Reader
open Stack Reductions R
variable {v c : ℕ}

def address (i : Idx c) (j : Pos) := unary i.val ++ unary (tag j)
def headerRead := prefixRead true ;; prefixRead false
def seek := headerRead ;; walk triple ;; walk skipLit

theorem header_ok (x y z : Word) (v c : ℕ) :
    Cost headerRead (s x y (unary v ++ unary c ++ z) [] [] [])
      (s x y z ((unary v ++ unary c).reverse) (ones v) []) (2*v+2+(2*c+2)) := by
  have a := prefix_ok x y (unary c ++ z) [] [] v true
  simp only [if_true,List.append_nil] at a
  rw [List.append_assoc,List.reverse_append]
  exact a.seq (prefix_ok _ _ _ _ _ c false)

theorem seek_ok (G : Form v c) (i : Idx c) (j : Pos) (x y : Word) :
    ∃ (l r : Word), satWord G = l ++ literalWord (G i j) ++ r ∧
    Cost seek (s (address i j ++ x) y (satWord G) [] [] [])
      (s x y (literalWord (G i j) ++ r) l.reverse (ones v) [])
      (4*(satWord G).length+2*(address i j).length+4) := by
  obtain ⟨cl,cr,eq,sz,_,hall,_⟩ :=
    split_at (fun k : Idx c => clause (G k)) i
  obtain ⟨jl,jr,e',sz',ha⟩ := split_clause (G i) j
  let hd := unary v ++ unary c
  let l := hd ++ cl.flatten ++ jl.flatten
  let r := jr ++ cr.flatten
  have e : satWord G = l ++ literalWord (G i j) ++ r := by
    change hd ++ (List.ofFn (fun k : Idx c => clause (G k))).flatten = _
    rw [eq,List.flatten_append,List.flatten_cons,e']
    simp [l,r]
  refine ⟨l,r,e,?_⟩
  have cm : ∀ a ∈ cl, Moves triple a := by
    intro a h
    obtain ⟨b,rfl⟩ := hall a h
    exact clause_moves _
  let f := literalWord (G i j) ++ r
  have a := header_ok (address i j ++ x) y (cl.flatten ++ (jl.flatten ++ f)) v c
  have b := walk_ok triple cl cm (unary (tag j) ++ x) y (jl.flatten ++ f) hd.reverse (ones v)
  have g := walk_ok skipLit jl ha x y f (cl.flatten.reverse ++ hd.reverse) (ones v)
  rw [sz] at b
  rw [sz'] at g
  have ea : unary v ++ unary c ++ (cl.flatten ++ (jl.flatten ++ f)) = satWord G := by
    rw [e]
    simp [f,l,hd]
  rw [ea, address, List.append_assoc] at a
  have hx : jl.flatten.reverse ++ (cl.flatten.reverse ++ hd.reverse) = l.reverse := by simp [l]
  rw [hx] at g
  have ab := a.seq (b.seq g)
  unfold seek
  change Cost (headerRead ;; walk triple ;; walk skipLit) _ _ _ at ab
  -- Associativity of sequence is reflected by using the same concrete syntax.
  rw [← List.append_assoc] at ab
  apply ab.le
  rw [← ea]
  simp only [address,unary,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

end Equilibrium.Complexity.Reader
