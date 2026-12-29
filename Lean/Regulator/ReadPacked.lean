import AngularInput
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

include a bc it f g
lemma read_packed (i : Letter l M) : evaluate (unitPoint u hu) (packed X T i) =
    (((1/4:ℝ) • argument (enter t u) x) i:ℂ) := by
  have e := apply_rows (row_norm _ _ _ _ (front_bound hr l a bc)) hu f (front_real it u hu)
  rw [packed,Pi.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
  congr 1
  rcases i with i|i
  · change evaluate (unitPoint u hu) (subst (X i) (front T)) = (x i:ℂ)
    rw [← eval_eq _ _ hu,e,g]
  simp only [Sum.elim_inr,argument,Pi.smul_apply,map_smul,front_real it,
    smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]

include hx hu
theorem read_pass (j : Rows loc (rawMark l M) hr d X) (m : d ≤ 1) (q : 0 ≤ d) (w : 0 ≤ c)
    (k : readsAngles Q (enter t u) x v) (i : AngleSlot (fine l M)) :
    evaluate (unitPoint u hu) (pass Q.angled X T i) = (v i:ℂ) := by
  have s := (pair hr a bc j m w q).2.1
  have r := fun z => (row_norm _ _ _ _ s z).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have h := Degrees.inside _ (box_arg _ _ f hx) (x := 1/4) (by norm_num)
  have z := apply_rows r hu h (read_packed hr it u hu x a bc f g) (Q.angled i)
  rw [pass,← eval_eq _ _ hu,z]
  exact k i

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
