import HessianEvaluation
import ReadReal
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
variable {J : Type}
lemma dilated_constant (n : 0 ≤ d) (e : d ≤ 1) (G : Series J) :
    dilate d G - atom 0 (entry 0 G) = dilate d (fromDegree 1 G) := by
  apply Degrees.same
  intro i
  rw [show entry i (_ - _) = _ from map_sub (projection i) (dilate d G) (atom 0 (entry 0 G))]
  change entry i (dilate d G) - entry i (atom 0 (entry 0 G)) = entry i _
  rw [readAtom,dilate,dilate,twist_entry (fun k => fit_power k n e),
    twist_entry (fun k => fit_power k n e),fromDegree,select_entry]
  by_cases a : 1 ≤ deg i
  · have f : (0 : J →₀ ℕ) ≠ i := by
      rintro rfl
      simp [deg,slots] at a
    simp [a,f]
  have j : deg i = 0 := Nat.eq_zero_of_not_pos a
  have v := YMCS.Ward.Scalar.slots_sum i
  rw [card_eq_zero.mp j,sum_empty] at v
  simp [j,v]

def expandAt (d : ℝ) (Z : SeriesMat l M) : SeriesMat l M :=
  Matrix.of fun i j => dilate d (Z i j)

lemma read_zero (G : Series J) (e : Propagation.Box (0:J → ℝ)) :
    evaluate (unitPoint 0 e) G = entry 0 G :=
  (YMCS.Ward.Scalar.read 0 G e).trans (YMCS.Ward.Scalar.at_zero G)

open ScoreRows.Propagation.Assembly.Moving (mat Op unitMat)
variable {Z : SeriesMat l M} {T₀ : Op l M}
theorem dilated_rows (n : 0 ≤ d) (e : d ≤ 1)
    (g : YMCS.KernelRows.Rows (geo l M hr) Z K)
    (f : Propagation.Box (0 : AngleSlot M → ℝ))
    (a : YMCS.Jacobian.read (unitPoint 0 f) Z = mat T₀) :
    YMCS.KernelRows.Rows (geo l M hr) (expandAt d Z - unitMat T₀) (d*K) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g i) n)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have z : (unitMat T₀) i j = atom 0 (entry 0 (Z i j)) := by
    rw [unitMat,YMCS.SpectralRows.embed,Matrix.map_apply,YMCS.SpectralRows.constEntry,← a]
    exact congrArg _ (read_zero _ f)
  rw [Matrix.sub_apply,z,expandAt,Matrix.of_apply,dilated_constant n e]
  simpa only [pow_one] using dilate_cost n e ((geo l M hr).edge i j) (Z i j) 1

end
end YMCS.Torus.Vacuum.Slice.Continuation
