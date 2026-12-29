import DoubleGibbs
import GibbsRegulator
import RepeatRaw
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

open Slice.Continuation
variable {A₀ : Field (fine l M) → ℝ} {U₀ : Field (fine l M)} {V₀ : Field M}
    (P : Form (Slice.bare l M τ A₀ V₀ U₀))
    (F₀ : Field (fine l M) → ℝ)

def cancelGaussian (x : Modes l M) (i : Slice.Free l M) :=
  (YMCS.Triple.g (x i))⁻¹

def physicalPacket (P : Form (Slice.bare l M τ A₀ V₀ U₀)) (F : Field (fine l M) → ℝ)
    (t R : ℝ) (x : Modes l M) :=
  packet (heat τ t) (stationaryFactor volume P t R) F U₀ V₀
    (Slice.offset P t x).ofLp (cancelGaussian x)

lemma undo (x : Modes l M) : (∏ i, cancelGaussian x i) = restoreGaussian x := by
  rw [show (∏ i, cancelGaussian x i) = (Angular.damp x)⁻¹ from prod_inv_distrib (fun i => YMCS.Triple.g (x i))]
  exact inv_eq_of_mul_eq_one_right (Angular.inverse x)

lemma haar (x : Space2 l M) : Angular.jac x.ofLp = haarSin x := by
  refine prod_congr rfl fun i _ => ?_
  by_cases h : ‖x i‖ = 0
  · simp [Angular.weight,h]
  simp [Angular.weight,h,Real.sinc_of_ne_zero h]

theorem actual_packet (t R : ℝ) (x : Modes l M) :
    (physicalPacket P F₀ t R x : ℂ) =
      (common volume P t R : ℂ) *
        ratioWeight P (fun Z => (F₀ Z:ℂ)) t x := by
  unfold physicalPacket packet localFactors
  rw [undo,haar,center_ratio U₀ _ V₀ τ t]
  simp only [ratioWeight,Comparison.displaced,common,Complex.ofReal_mul]
  ring

theorem actual_integral {W : Comparison.Window l M}
    (j : Identifies W P t R) (p : 0 < t) (d : 0 < R)
    (h : Admitted (fun Z => (F₀ Z:ℂ))) :
    W.cut.applyK (heat τ t) F₀ V₀ =
      ∫ x, physicalPacket P F₀ t R x ∂Conditioned.product volume R := by
  apply Complex.ofReal_injective
  rw [congrFun (W.cast _ F₀) V₀,absolute_raw P j p d h,← integral_const_mul,
    ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => (actual_packet P F₀ t R x).symm)

lemma factors_nn (t : ℝ) (x : Modes l M) :
    0 ≤ localFactors (heat τ t) U₀ V₀ (Slice.offset P t x).ofLp (cancelGaussian x) := by
  unfold localFactors
  rw [undo,haar]
  exact mul_nonneg (mul_nonneg (positive_kernel _ _ _).le
    (prod_nonneg (fun _ _ => sq_nonneg _))) (exp_pos _).le

end Repeated

end
end YMCS.Torus.Vacuum.Forest
