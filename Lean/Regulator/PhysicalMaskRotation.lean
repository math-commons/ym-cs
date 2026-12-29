import MaskedPhysical
import RealDomain
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)
open Comparison MeasureTheory YMCS.Vertices
open Forest (LawIndex component)
open YMCS.RootSplit
variable {Λ : ℝ} {U : Field (fine l M)} {R : Field M} {I : Laws (fine l M)}

theorem masked_rotation {g : Frames M} {F : Field (fine l M) → ℝ}
    (W : Form (Slice.bare l M τ F R U))
    (W' : Form (Slice.bare l M τ F (rotate g R) (rotate (expand l M g) U)))
    {J : Field (fine l M) → ℂ} (adm : Slice.Admitted J)
    (h : Previous F U g) (p : 0 < ε) (e : 0 < δ) :
    maskedValue W J ε δ = maskedValue W' J ε δ := by
  funext D
  have pr := YMCS.Conditioned.rotations volume (div_pos e p) (high l M g)
  have comm (X : Modes l M) : active D (fun i => high l M g i (X i)) =
      fun i => high l M g i (active D X i) := by
    funext i
    simp only [active]
    split <;> simp
  let R₀ : Modes l M ≃ᵐ Modes l M := MeasurableEquiv.piCongrRight
    (fun i => (high l M g i).toHomeomorph.toMeasurableEquiv)
  let ν := YMCS.Conditioned.product (ι := Free l M) (volume : Measure Colour.Triple) (δ/ε)
  have hc : ν.map R₀ = ν := pr.map_eq
  have z₀ := integral_map_equiv (μ := ν) R₀ (fun X => varying W' J ε (active D X))
  rw [hc] at z₀
  symm
  refine z₀.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  change varying W' J ε (active D (fun i => high l M g i (X i))) = varying W J ε (active D X)
  rw [comm]
  exact varying_pair W W' h _ _ _ (adm.inv _ _) (adm.inv _ _)

end
end YMCS.Torus.Vacuum.Slice.Continuation
