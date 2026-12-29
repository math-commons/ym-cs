import CoupledDomain
import Conditioned
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open Slice Comparison.Window
variable {l : ℕ+} {M : Shape} {r : ℝ}

def damp (X : Modes l M) := ∏ i, YMCS.Triple.g (X i)

lemma inverse (X : Modes l M) : damp X * restoreGaussian X = 1 := by
  rw [damp,restoreGaussian,PiLp.norm_sq_eq_of_L2]
  simp only [YMCS.Triple.g,← Real.exp_sum,← Real.exp_add,← Finset.sum_div,
    Finset.sum_neg_distrib,neg_div,neg_add_cancel,Real.exp_zero]

variable (ν : Measure Triple) [ν.IsAddHaarMeasure]
open YMCS.Conditioned

lemma mass (p : 0 < r) : 0 < Conditioned.Z ν r := YMCS.Triple.positive ν p

lemma balls_pi (l : ℕ+) (M : Shape) (r : ℝ) :
    balls l M r = Set.univ.pi (fun _ => Metric.closedBall 0 r) := by
  ext X
  simp [balls,Set.mem_pi]

theorem gaussian_measure (p : 0 < r) :
    (product ν r : Measure (Modes l M)) =
      weighted ((ENNReal.ofReal (Conditioned.Z ν r))⁻¹ ^ Fintype.card (Free l M))
        ((angularLaw ν).restrict (balls l M r)) damp := by
  rw [balls_pi,angularLaw,Measure.restrict_pi_pi]
  exact weighted_pi _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mass ν p)).ne')
    (YMCS.Triple.finite ν r) (fun _ => (Real.exp_pos _).le)

theorem remove_gaussian (p : 0 < r) (f : Modes l M → ℂ) :
    (∫ X in balls l M r, f X ∂angularLaw ν) =
    (Conditioned.Z ν r ^ Fintype.card (Free l M)) •
      ∫ X, restoreGaussian X • f X ∂product ν r := by
  have m : Measurable (damp (l := l) (M := M)) := by unfold damp YMCS.Triple.g; fun_prop
  have hn (x : Modes l M) : 0 ≤ damp x :=
    prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [gaussian_measure ν p,evaluate_weighted _ m hn,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mass ν p).le,inv_pow,smul_inv_smul₀ (pow_ne_zero _ (mass ν p).ne')]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_smul,inverse,one_smul])

end
end YMCS.Torus.Vacuum.Angular
