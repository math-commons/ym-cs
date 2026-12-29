import ReadPacked
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable (p : 0 < t)
  (rr : ∀ z : Angular.R, Box z → Angular.undo (t • z) =
    YMCS.Ward.Link.rad (length (t • z)) • (t • z))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U)
  (u : AngleSlot M → ℝ) (hu : Box u)

variable {Q : Background l M} (x : Slot l M → ℝ) (v : AngleSlot (fine l M) → ℝ)
  (a : Rows (fineMark M) (fineMark M) hr c T) (bc : c ≤ 1)
  (f : Box (enter t u)) (hx : Box x)
  (g : ∀ i, evaluateReal (X i) (enter t u) = (x i:ℂ))

include p rr ou
theorem read_canonical {Y : Transition l M} (yn : ∀ i, ‖Y i‖ ≤ 1)
    (r₁ : ∀ i, evaluate (unitPoint u hu) (Y i) = (v i:ℂ)) (i : AngleSlot (fine l M)) :
    YMCS.Ward.Scalar.value (canonical Y U i) u =
      (YMCS.Ward.Link.angular (t/2) (Vacuum.lift (atField t v)) i:ℂ) := by
  have hv : Box v := by
    intro k
    have z : ‖evaluate (unitPoint u hu) (Y k)‖ ≤ 1 := (contract _ _).trans (yn k)
    rw [r₁,Complex.norm_real,Real.norm_eq_abs] at z
    exact z
  have j := apply_rows yn hu hv r₁ (U i)
  rw [eval_eq _ _ hu,eval_eq _ _ hv,ou _ hv] at j
  rw [← YMCS.Ward.Scalar.read _ _ hu]
  change evaluate (unitPoint u hu) (canonical Y U i) = _
  rw [canonical,map_smul,map_add,r₁,j,radial_read p rr v hv,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_add]

include a bc it f g hx hu
theorem from_trial (j : Rows loc (rawMark l M) hr d X) (m : d ≤ 1) (q : 0 ≤ d) (w : 0 ≤ c)
    (k : readsAngles Q (enter t u) x v) (yn : ∀ i, ‖pass Q.angled X T i‖ ≤ 1)
    (i : AngleSlot (fine l M)) :
    YMCS.Ward.Scalar.value (canonical (pass Q.angled X T) U i) u =
      (YMCS.Ward.Link.angular (t/2) (Vacuum.lift (atField t v)) i:ℂ) :=
  read_canonical p rr ou u hu v yn (read_pass hr it u hu x v a bc f hx g j m q w k) i

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
