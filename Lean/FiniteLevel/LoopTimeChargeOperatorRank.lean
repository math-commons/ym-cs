import LoopTimeChargeGenerated
/-!
# Finite-dimensional range of the entire polynomial compression map
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem operator_range (i : ℕ) :
    LinearMap.range (compressed A i) = Submodule.span ℂ (Set.range fun m : Fin (2*k+1) =>
      compressed A i (Chebyshev.U ℂ m.val)) := by
  refine le_antisymm (generated _ ?_) (Submodule.span_le.mpr ?_)
  · intro m
    by_cases z : m < 2*k+1
    · exact Submodule.subset_span ⟨⟨m,z⟩,rfl⟩
    rw [show compressed A i (Chebyshev.U ℂ m) = 0 from
      compressed_mode A h a v i (by omega : 2*k < m)]
    exact Submodule.zero_mem _
  rintro _ ⟨m,rfl⟩
  exact ⟨_,rfl⟩

theorem operator_dimension (i : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (compressed A i)) ∧
      Module.finrank ℂ (LinearMap.range (compressed A i)) ≤ 2*k+1 := by
  rw [operator_range A h a v]
  exact ⟨FiniteDimensional.span_of_finite _ (Set.finite_range _),
    (finrank_range_le_card (R:=ℂ) _).trans_eq (Fintype.card_fin _)⟩

end Charge

#print axioms Charge.operator_range
#print axioms Charge.operator_dimension

end YMCS.Torus.WilsonLoop.Time
