import WhiteningReadback
import UniformOffsets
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)

variable {μ ν θ : ℝ} (pr : P =ᶠ[𝓝 1] A) (spec : Spectral B t μ Λ ν θ hr Z)


open Comparison.Window

def highArgument (z ε : ℝ) (x : Modes l M) : Slot l M → ℝ :=
  (ε/z) • (fun i => x i.1 i.2)

theorem high_ball (a : 0 < z) (b : 0 < ε) (p : 0 < d) (s : δ ≤ d*z)
    {X : Modes l M} (h : X ∈ balls l M (δ/ε)) : ‖highArgument z ε X‖ ≤ d := by
  refine (pi_norm_le_iff_of_nonneg p.le).mpr fun i => ?_
  rw [highArgument,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos b a)]
  refine (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ i.2).trans (h i.1))
    (div_pos b a).le).trans ?_
  rw [show ε/z*(δ/ε) = δ/z by field_simp]
  exact (div_le_iff₀ a).mpr s

theorem high_offset {F : Space2 l M → ℝ} (W : Form F) (a : 0 < z)
    (ε : ℝ) (X : Modes l M) :
    injection (YMCS.HighForm.root W.symm) z (highArgument z ε X) = offset W ε X := by
  change z • YMCS.HighForm.root W.symm ((ε/z) • WithLp.toLp 2 X) = _
  rw [map_smul,smul_smul,mul_div_cancel₀ _ a.ne']
  rfl

lemma positive_moment (c : Kinetic E m H q r D) : Kinetic E m H q r |D| := by
  refine ⟨c.matched,c.localAt,?_⟩
  intro V v W i x w b
  have g := b i
  rw [dist_self,mul_zero,Real.exp_zero,one_mul] at g
  exact (c.weighted V v W i x w b).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) ((norm_nonneg _).trans g))

include gate cover core pr spec hu rep in
theorem physical_motion (c : PositiveChart Λ θ Z V)
    (W : CoreForm E t u) (a : 0 < z) (ε : ℝ) (X : Modes l M) :
    Comparison.displaced W ε X = pushedField Y V t z u (highArgument z ε X) := by
  have hw := unit_box ((gate.inside (hu.trans cover.2.1).le).trans (hu.trans cover.2.1).le)
  have e := root_readback gate cover core hu pr spec c hw W
  rw [pushedField,high_agrees hw _ e,high_offset W a,
    ← center_readback gate cover core hu rep]
  rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
