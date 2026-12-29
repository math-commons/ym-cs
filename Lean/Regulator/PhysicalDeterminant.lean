import ClosedRelative
import HessianNormalization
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

open Angular
def slotsEquiv (l : ℕ+) (M : Shape) : Space2 l M ≃ₗ[ℝ] (Slot l M → ℝ) where
  toFun := flatten
  invFun := ScoreRows.vector
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma slot_unit (i : Slot l M) : (slotsEquiv l M).symm (Pi.single i 1) =
    pulse i.1 i.2 := by
  ext j a
  have v := congrFun (insert_pulse i) (.inl (j,a))
  change pulse i.1 i.2 j a = _ at v
  change (Pi.single i 1 : Slot l M → ℝ) (j,a) = _
  simpa [Pi.single_apply] using v.symm

theorem actual_det (O : Op l M) : (mat O).det = Complex.ofRealHom (LinearMap.det O) := by
  let e := slotsEquiv l M
  let F := e.toLinearMap.comp (O.comp e.symm.toLinearMap)
  have k : Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' F) = mat O := by
    ext i j
    change Complex.ofRealHom (LinearMap.toMatrix' F i j) = _
    rw [LinearMap.toMatrix'_apply]
    change Complex.ofRealHom (O ((slotsEquiv l M).symm (Pi.single j 1)) i.1 i.2) = _
    rw [slot_unit]
    rfl
  rw [← k,← RingHom.map_det,LinearMap.det_toMatrix']
  exact congrArg Complex.ofRealHom (LinearMap.det_conj O e)

def detUnit (l : ℕ+) (M : Shape) (H : ℝ) := Real.sqrt (H⁻¹ ^ Fintype.card (Slot l M))

lemma scaled_det {L : Space2 l M → ℝ} (W : Form L) (hh : 0 < H) (pd : 0 < d)
    (e : (d:ℂ)^2 * (H⁻¹ • mat W.op).det = 1) :
    (Real.sqrt (LinearMap.det W.op))⁻¹ = detUnit l M H * d := by
  rw [Matrix.det_smul_of_tower,actual_det,Complex.real_smul,Complex.ofRealHom_eq_coe,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_one,Complex.ofReal_inj] at e
  have a := determinant_pos W
  have k := congrArg Real.sqrt e
  rw [Real.sqrt_one,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pd.le,
    Real.sqrt_mul (by positivity),← mul_assoc,mul_comm d] at k
  exact (eq_inv_of_mul_eq_one_left k).symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
