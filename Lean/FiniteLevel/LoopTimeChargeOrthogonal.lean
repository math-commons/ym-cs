import LoopTimeChargeMeanPositive
/-!
# Lower bound for the Haar-averaged trivial component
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


lemma Rated.mean_lower {d : ℕ} (p : Rated f d) (v : 0 < d) (w : f 1 = 1) :
    (1/d:ℂ) ≤ ∫ h, f h * conj (f h) ∂ν := by
  have h := PositiveType.mean ν (p.remove v 1)
  simp only [coincident,constantPiece,w,map_one,mul_one,one_mul,inv_one] at h
  have u := p.positive.cont
  have t : Continuous (fun x => f x * conj (f x)) := u.mul (Complex.continuous_conj.comp u)
  rw [integral_sub (t.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const _),integral_const,probReal_univ,one_smul] at h
  exact sub_nonneg.mp h

lemma Rated.piece_lower {d : ℕ} (p : Rated f d) (v : 0 < d) (w : f 1 = 1) :
    (1/(d:ℝ)^2:ℝ) ≤ (∫ h, constantPiece f d h ∂ν).re := by
  have y := (Complex.nonneg_iff.mp (sub_nonneg.mpr (p.mean_lower ν v w))).1
  rw [Complex.sub_re] at y
  have z : (1/(d:ℝ)) ≤ (∫ h, f h * conj (f h) ∂ν).re := by
    simpa only [Complex.div_natCast_re,Complex.one_re] using sub_nonneg.mp y
  simp only [constantPiece,integral_div,Complex.div_natCast_re]
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right z (by positivity)

end Charge

#print axioms Charge.Rated.mean_lower
#print axioms Charge.Rated.piece_lower

end YMCS.Torus.WilsonLoop.Time
