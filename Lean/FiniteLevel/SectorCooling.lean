import SectorIndex
/-!
# Obtain a physical pair comparison from an indexed response without fixing fermion variables
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

variable [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J]
variable {r d : ℕ} {a v b C : ℝ}

theorem indexed_reading (i : ℕ) :
    CapSignal.part (regularGrid m) l n (2^i) j =
      ((columns n m j h).layers (indexLaw n m j J) i).mass (indexLaw n m j J) := by
  rw [layer_reading n m j h]
  exact (Kernel.indexed_partition _ i).symm

theorem cool_sectors (ha : 0 < a) (hv : 0 < v) (p : 0 < b)
    (q : (r:ℝ)*b < v*a) (c : 0 < C) (t : C ≤ (b*C)^(2^(d+1)))
    (z : 0 < CapSignal.part (regularGrid m) l n 1 j) (u : sectors n m j h r a v) :
    ∃ i ≤ d, chilled l n m j i C := by
  obtain ⟨ξ,o,w,f,cw,e,y,g⟩ := u
  rw [← columns_mass n m j h] at z
  obtain ⟨x,s⟩ := Kernel.detect_sector (columns n m j h) ξ (columns_symm n m j h)
    (Kernel.individual f) cw e ha hv (b:=b) (by rw [Fintype.card_fin];exact q) z y g
  obtain ⟨i,k,hg⟩ := Kernel.cool _ (columns_symm n m j h) p c t s
  refine ⟨i,k,?_⟩
  rw [chilled,indexed_reading n m j h,indexed_reading n m j h]
  exact hg

#print axioms indexed_reading
#print axioms cool_sectors

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
