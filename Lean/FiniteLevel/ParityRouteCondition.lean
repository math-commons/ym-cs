import ParityGaussianStage
/-!
# Total cumulance on the Gaussian of a solved Schur route

The high kernel uses the same whitening and the same low lift as
Route.reconstruct. Product integrability follows from polynomiality.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace YMCS.Curvature.Block.Route
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Matching
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
variable (r : Route M (β/l.val) (Schur.step l M τ C))

local instance matchingMeasure {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c) :
    MeasurableSpace s.reconstruct.space := borel _

local instance matchingBorel {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c) :
    BorelSpace s.reconstruct.space := ⟨rfl⟩

local instance modeMeasure : MeasurableSpace (Space2 l M) := borel _
local instance modeBorel : BorelSpace (Space2 l M) := ⟨rfl⟩

def realLaw {N : Shape} {b : ℝ} {c : Schur.Cov N} (s : Route N b c) : Average (Fields N) :=
  Average.image s.reconstruct.map

def lowMap : Fields M →L[ℝ] Fields (fine l M) :=
  LinearMap.toContinuousLinearMap {
    toFun := lowLift B
    map_add' := map_add _
    map_smul' := low_scalar B }

def highMap : Space2 l M →L[ℝ] Fields (fine l M) :=
  LinearMap.toContinuousLinearMap {
    toFun := highLift W
    map_add' := map_add _
    map_smul' := high_scalar W }

def condition : Stage (Fields (fine l M)) (Fields M) :=
  Stage.gaussian (lowMap B) (highMap W)

lemma condition_eq (f : Fields (fine l M) → ℝ) (x : Fields M) :
    (condition B W).mean f x =
      ∫ z, f (lowLift B x + highLift W z) ∂stdGaussian (Space2 l M) := rfl

theorem disintegrate :
    (move B old ht W r).realLaw.Agrees ((condition B W).lift r.realLaw) := by
  letI : MeasurableSpace (WithLp 2 (r.reconstruct.space × Space2 l M)) := borel _
  letI : BorelSpace (WithLp 2 (r.reconstruct.space × Space2 l M)) := ⟨rfl⟩
  intro f p
  have q := p.pull (combine B W r.reconstruct.map)
  exact integrate_high (E:=r.reconstruct.space) (G:=Space2 l M)
    q.continuous (q.integrable _)

theorem third_condition {h f g : Fields (fine l M) → ℝ} (c : Poly h) (a : Poly f) (b : Poly g) :
    let K := condition B W
    let μ := r.realLaw
    (move B old ht W r).realLaw.third h f g =
      μ.eval (K.triple h f g) + μ.third (K.mean h) (K.mean f) (K.mean g) +
      μ.cov (K.mean f) (K.pair h g) + μ.cov (K.mean g) (K.pair h f) +
      μ.cov (K.mean h) (K.pair f g) :=
  (Average.Agrees.third (disintegrate B old ht W r) c a b).trans
    ((condition B W).third_total r.realLaw c a b)

#print axioms condition_eq
#print axioms disintegrate
#print axioms third_condition
end YMCS.Curvature.Block.Route
end
