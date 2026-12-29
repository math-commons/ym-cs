import TightFaces

/-!
# Reaching every face and all eight vertices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : Span}

lemma full_corner : Corner univ := by
  let L := mirror.image Board.turn
  have p : Front L := by
    intro v h
    obtain ⟨z,e,rfl⟩ := mem_image.mp h
    change z 0 = false
    exact (show ∀ x ∈ mirror, x 0 = false by simp [mirror,Board.join,Board.flip,base]) z e
  let M := (Board.join L L).image Board.turn
  have q : Front M := by
    intro v h
    obtain ⟨z,e,rfl⟩ := mem_image.mp h
    have f (x) (u : x ∈ L) : x 0 = false := by
      obtain ⟨s,b,rfl⟩ := mem_image.mp u
      change s 1 = false
      exact (show ∀ x ∈ mirror, x 1 = false by simp [mirror,Board.join,Board.flip,base]) s b
    change z 0 = false
    rcases mem_union.mp e with b|b
    · exact f z b
    obtain ⟨s,t,rfl⟩ := mem_image.mp b
    exact f s t
  have b : Corner (Board.join M M) := (((Corner.base.pair base_front).spin.pair p).spin.pair q)
  have y : (Board.join M M).card = Fintype.card Vertex := by
    rw [twice_card q,show M.card = (Board.join L L).card from card_image_of_injective _ turn_inj,
      twice_card p,show L.card = mirror.card from card_image_of_injective _ turn_inj,
      mirror_size,vertex_count]
  rwa [eq_of_subset_of_card_le (subset_univ (Board.join M M)) (by rw [card_univ,y])] at b

#print axioms full_corner

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
