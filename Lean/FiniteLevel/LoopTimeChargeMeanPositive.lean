import LoopTimeChargeRemove
/-!
# A positive-type coefficient has nonnegative Haar average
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
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {G : Type} [Group G] {n : ℕ}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] 
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]



variable [ν.IsMulRightInvariant] {f : G → ℂ}

lemma PositiveType.mean (p : PositiveType f) : 0 ≤ ∫ g, f g ∂ν := by
  obtain ⟨I,i,u,c,e⟩ := p
  have h := gram_integral ν c c
  simp_rw [← e,integral_mul_right_eq_self] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [← h]
  refine sum_nonneg (fun j _ => ?_)
  rw [mul_comm,Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

end Charge

#print axioms Charge.PositiveType.mean

end YMCS.Torus.WilsonLoop.Time
