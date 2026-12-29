import MixedIntegral
/-!
# The physical relative integral needs no common anchor price
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

variable [LinearOrder (Free l M)] (b : Anchors s q C G) {C₀ : ℝ} (a : Tuning s C₀ P)
    (u : J → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)

include b in
theorem separate_exponent (X : Modes l M) (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t) :
    PatchLaw.exponent (input s q G) P univ (factors s q u) X =
    exponentAt G P.t (combined (atSource s P X) u) (joint_unit (atSource_small s P X hx a) hu) := by
  rw [← (exp_labels s q G b (joint_unit (atSource_small s P X hx a) hu) P.t).tsum_eq,
    PatchLaw.exponent]
  exact tsum_congr (fun d => by rw [if_pos (subset_univ _),actual_term s q G d X hx])

#print axioms separate_exponent
end
end YMCS.Torus.Vacuum.Slice.TwoFields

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

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}
open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)

open YMCS.Vertices Comparison
variable (T : Parameters) (Y : Modes l M)
  {U : Field (fine l M)} {R : Field M}
  (W : Form (Slice.bare l M τ (normalizedAction β A) R U))
  {J : Field (fine l M) → ℂ} {c : ℂ}

variable (W₀ : Form (leftAction E (atField (halfWidth s*d) u)))
  (ev₀ : YMCS.Jacobian.read (unitPoint u hu) V = mat (HighForm.root W₀.symm))
  (h₀ : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (f₀ : HighFits P d (scaleHigh S) δ) (pp : 0 < P.rootFee)
  (small : scaleHigh S * P.rootFee ≤ 1/4) (hb : 0 < β)
  (step : β*T.t^2 = (l.val:ℝ))
  (e : income A J ρ c G)

open MeasureTheory YMCS.Occurrence YMCS.OutputRow YMCS.Vertices
open TwoFields.Coarse
variable [LinearOrder (Free l M)]

namespace Realization
include j p a f₀ h₀ ev₀ pr room e pp small hb step
theorem mixed_relative {K₀ : ℝ}
    (b₀ : TwoFields.Anchors S (TwoFields.corners l M) K (j.family V d (scaleHigh S) ρ G))
    (t₀ : TwoFields.Coarse.Ready S K₀ T) :
    relative volume (A := normalizedAction β A) (V := outputLink s d u)
        (U := E.center (outputLink s d u)) (τ := τ) W₀ T.t (T.δ/T.t) J =
      mixIntegral S T (j.family V d (scaleHigh S) ρ G) u hu := by
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (T.tp.trans_le T.td) T.tp)]
    with Y hY
  have hv := atSource_small S T Y hY t₀.toTuning
  refine (j.physical_source u hu p a pr room S T Y W₀ ev₀ h₀ f₀ pp small hb step e hv).symm.trans ?_
  exact congrArg Complex.exp ((TwoFields.separate_exponent S _ _ b₀ t₀.toTuning
    (Conversion.coord (unitPoint u hu)) (fun _ => (unitPoint u hu).le _) Y hY).symm.trans
      (unchanged S _ _ T Y _ univ).symm)
end Realization


#print axioms Realization.mixed_relative
end
end YMCS.Torus.Vacuum.Slice.Continuation
