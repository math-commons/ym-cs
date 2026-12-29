import SchurIndependent
/-!
# Fubini for one step of the actual reconstructed Gaussian
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
open ProbabilityTheory MeasureTheory

namespace Route

variable (r : Route M (β/l.val) (Schur.step l M τ C))

local instance noiseMeasure {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c) :
    MeasurableSpace s.reconstruct.space := borel _

local instance noiseBorel {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c) :
    BorelSpace s.reconstruct.space := ⟨rfl⟩

local instance highMeasure : MeasurableSpace (Space2 l M) := borel _
local instance highBorel : BorelSpace (Space2 l M) := ⟨rfl⟩

def average {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c)
    (F : Fields N → ℂ) := ∫ z, F (s.reconstruct.map z) ∂stdGaussian s.reconstruct.space

def kernel (F : Fields (fine l M) → ℂ) (x : Fields M) : ℂ :=
  ∫ z, F (lowLift B x + highLift W z) ∂stdGaussian (Space2 l M)

theorem split_average {F : Fields (fine l M) → ℂ} (f : Continuous F)
    (i : Integrable (fun z => F ((move B old ht W r).reconstruct.map z))
       (stdGaussian (move B old ht W r).reconstruct.space)) :
    (move B old ht W r).average F = r.average (kernel B W F) := by
  letI : MeasurableSpace (WithLp 2 (r.reconstruct.space × Space2 l M)) := borel _
  letI : BorelSpace (WithLp 2 (r.reconstruct.space × Space2 l M)) := ⟨rfl⟩
  exact integrate_high (E:=r.reconstruct.space) (G:=Space2 l M)
    (f.comp (combine B W r.reconstruct.map).continuous) i

end Route

#print axioms Route.average
#print axioms Route.kernel
#print axioms Route.split_average

end YMCS.Curvature.Block
