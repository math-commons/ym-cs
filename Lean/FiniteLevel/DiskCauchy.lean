import PackShort
/-!
# Taylor coefficients on the closed unit disk
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Metric MeasureTheory

structure Regular (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g (closedBall 0 1)
  cap : ∀ z ∈ closedBall (0:ℂ) 1, ‖g z‖ ≤ 1

def series (g : ℂ → ℂ) := (cauchyPowerSeries g 0 1).coeff

variable {g : ℂ → ℂ}

lemma Regular.cap_coeff (a : Regular g) (n : ℕ) : ‖series g n‖ ≤ 1 := by
  have pt (θ : ℝ) : circleMap (0:ℂ) 1 θ ∈ closedBall 0 1 :=
    sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
  have c : Continuous (fun v : ℝ => ‖g (circleMap 0 1 v)‖) :=
    (a.diff.continuousOn.comp_continuous (continuous_circleMap _ _) pt).norm
  have v := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 2*π by positivity)
    (c.intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ)))
    (fun θ _ => a.cap _ (pt θ))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at v
  have b := norm_cauchyPowerSeries_le g 0 1 n
  have e := (cauchyPowerSeries g 0 1 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,prod_const_one,mul_one] at e
  apply e.trans
  refine b.trans ?_
  simp only [abs_one,inv_one,one_pow,mul_one]
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2*π)).mpr (by simpa using v)

variable {z : ℂ}

lemma Regular.expansion (a : Regular g) (h : ‖z‖ < 1) :
    HasSum (fun j : ℕ => z^j * series g j) (g z) := by
  have v := a.diff.hasFPowerSeriesOnBall (R:=1) (by norm_num)
  have e := v.hasSum (y:=z) (by rwa [eball_coe,mem_ball,dist_zero_right])
  simpa only [NNReal.coe_one,zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul,series] using e

lemma Regular.origin (a : Regular g) : series g 0 = g 0 := by
  have h := a.expansion (z:=0) (by simp)
  rw [← h.tsum_eq,tsum_eq_single 0]
  · simp
  intro b u
  simp [zero_pow u]

#print axioms Regular.cap_coeff
#print axioms Regular.expansion
#print axioms Regular.origin

end YMCS.Marked.FiniteLevel.ThinDisk
