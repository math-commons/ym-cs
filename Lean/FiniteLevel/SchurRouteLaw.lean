import SchurSequence
/-!
# Exact bare curl law and uniform axial reading for every compact route
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}

namespace Route

variable {m n : ℕ} (r : Route (cube L) β (Schur.wilson (cube L)))

local instance spaceMeasure {N : Shape} {c : Schur.Cov N} (s : Route N β c) :
    MeasurableSpace s.reconstruct.space := borel _

local instance spaceBorel {N : Shape} {c : Schur.Cov N} (s : Route N β c) :
    BorelSpace s.reconstruct.space := ⟨rfl⟩

def fieldMap : r.reconstruct.space →L[ℝ] Config L := Real.sqrt β • r.reconstruct.map

def distribution : Measure (Config L) := (stdGaussian r.reconstruct.space).map r.fieldMap

theorem curvature_law : r.distribution.map (curvature L) = (law L).map (curvature L) :=
  true_flux r.coupling r.reconstruct.exactness

theorem pair_match (n : ℕ) :
    (∫ A, observable L n A ∂r.distribution) = ∫ A, observable L n A ∂law L := by
  letI : IsGaussian r.distribution :=
    (IsGaussian.hasGaussianLaw_id.map r.fieldMap).isGaussian_map
  have h : MaxwellTests r.distribution :=
    Readout.tests (B:=r.fieldMap) (normalize r.coupling r.readout)
  exact h.mixed n

theorem pair_lower (e : L.val = 8*m*n) (u : 0 < m) (v : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ A, observable L n A ∂r.distribution := by
  rw [pair_match]
  exact reading_lower e u v

theorem curvature_test {F : Flux L → ℂ} (g : Continuous F) :
    (∫ A, F (curvature L A) ∂r.distribution) = ∫ A, F (curvature L A) ∂law L := by
  have h : Measurable (curvature L) := by
    change Measurable (fun A : Config L => fun c x a b => face (A c) x a b)
    unfold face
    fun_prop
  have j := congrArg (fun μ => ∫ z, F z ∂μ) r.curvature_law
  exact ((integral_map h.aemeasurable g.aestronglyMeasurable).symm.trans
    j).trans (integral_map h.aemeasurable g.aestronglyMeasurable)

end Route

#print axioms Route.curvature_law
#print axioms Route.pair_match
#print axioms Route.pair_lower
#print axioms Route.curvature_test

end YMCS.Curvature.Block
