import NormalCoefficients
/-!
# A scalar Cauchy bound for the full normal Taylor forms
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory Metric
variable {ι : Type*} [Fintype ι]
variable {j : ℕ}

open scoped Topology
variable {L M : ℝ} {f : (ι → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ}

structure Disk (f : (ι → ℂ) → ℂ) (L M : ℝ) : Prop where
  pos : 0 < L
  analytic : AnalyticOnNhd ℂ f (closedBall 0 (2*L))
  cost : ∀ y ∈ closedBall (0 : ι → ℂ) (2*L), ‖f y‖ ≤ M


open Real in
lemma circle_cost {g : ℂ → ℂ} (d : DifferentiableOn ℂ g (closedBall 0 1))
    (hc : ∀ z ∈ closedBall (0:ℂ) 1, ‖g z‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries g 0 1 n (fun _ => 1)‖ ≤ M := by
  have pt (θ : ℝ) : circleMap (0:ℂ) 1 θ ∈ closedBall 0 1 :=
    sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
  have c : Continuous (fun v : ℝ => ‖g (circleMap 0 1 v)‖) :=
    (d.continuousOn.comp_continuous (continuous_circleMap _ _) pt).norm
  have v := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 2*π by positivity)
    (c.intervalIntegrable _ _) (intervalIntegrable_const (c:=M))
    (fun θ _ => hc _ (pt θ))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at v
  have b := norm_cauchyPowerSeries_le g 0 1 n
  have e := (cauchyPowerSeries g 0 1 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,prod_const_one,mul_one] at e
  apply e.trans
  refine b.trans ?_
  simp only [abs_one,inv_one,one_pow,mul_one]
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2*π)).mpr (by simpa using v)


namespace Disk
variable (h : Disk f L M)
include h

lemma inside : (0 : ι → ℂ) ∈ closedBall 0 (2*L) :=
  mem_closedBall_self (mul_nonneg (by norm_num) h.pos.le)

lemma line {v : ι → ℂ} (a : ‖v‖ ≤ 2*L) (hp : HasFPowerSeriesAt f p 0) :
    let u := ContinuousLinearMap.toSpanSingleton ℂ v
    DifferentiableOn ℂ (f ∘ u) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f (u z)‖ ≤ M) ∧
      p.compContinuousLinearMap u = cauchyPowerSeries (f ∘ u) 0 1 := by
  let u := ContinuousLinearMap.toSpanSingleton ℂ v
  have m : Set.MapsTo u (closedBall 0 1) (closedBall 0 (2*L)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    change ‖z • v‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans a
  have d := h.analytic.differentiableOn.comp u.differentiable.differentiableOn m
  have e : HasFPowerSeriesAt f p (u 0) := by simpa using hp
  refine ⟨d,fun z hz => h.cost _ (m hz),?_⟩
  exact e.compContinuousLinearMap.eq_formalMultilinearSeries
    (d.hasFPowerSeriesOnBall (R := 1) (by norm_num)).hasFPowerSeriesAt

end Disk

#print axioms circle_cost
#print axioms Disk.line

end YMCS.Normal
