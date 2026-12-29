import DepthAnalytic
set_option autoImplicit false
open Filter Topology Metric Set
open YMCS.SignedCover.TiltDisk
namespace YMCS.AnalyticHistory
noncomputable section
variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {K ε : ℝ}

lemma relative_exp {z w : ℂ} (b : ‖w‖ ≤ K) :
    dist (Complex.exp (z-w)) 1 ≤ ‖Complex.exp z - Complex.exp w‖ * Real.exp K := by
  rw [dist_eq_norm,Complex.exp_sub,div_sub_one (Complex.exp_ne_zero _),div_eq_mul_inv,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Complex.exp_neg,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rwa [norm_neg]))

lemma centered_log (K : ℝ) (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (o : X) (f g : C(X, ℂ)), (∀ x, ‖g x‖ ≤ K) →
      (∀ x, ‖Complex.exp (f x) - Complex.exp (g x)‖ ≤ δ) →
      ∀ x, ‖(f x - f o) - (g x - g o)‖ ≤ ε := by
  let t := min ε (1/2)
  have ht : 0 < t := lt_min h (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨δ,i,j⟩ := Metric.continuousAt_iff.mp
    (continuousAt_clog Complex.one_mem_slitPlane) (t/2) (half_pos ht)
  refine ⟨δ/2 / Real.exp K,by positivity,?_⟩
  intro o f g b e
  let q : C(X, ℂ) := f - g
  let y := fun x => Complex.log (Complex.exp (q x))
  have bound (x) : ‖y x‖ ≤ t/2 := by
    have a : dist (Complex.exp (q x)) 1 < δ :=
      (relative_exp (z := f x) (b x)).trans_lt
        ((le_div_iff₀ (Real.exp_pos _)).mp (e x) |>.trans_lt (half_lt_self i))
    simpa only [Complex.log_one,dist_zero_right] using (j a).le
  have z (x) : Complex.exp (y x) = Complex.exp (q x) := Complex.exp_log (Complex.exp_ne_zero _)
  have p (x : X) (_ : x ∈ univ) :
      ∃ w : ℂ, ‖w‖ ≤ t ∧ Complex.exp (q x - q o) = Complex.exp w := by
    refine ⟨y x - y o,(norm_sub_le ..).trans ((add_le_add (bound x) (bound o)).trans
      (add_halves _).le),?_⟩
    rw [Complex.exp_sub,Complex.exp_sub,z,z]
  have r := lift_small isPreconnected_univ (q.continuous.sub continuous_const).continuousOn
    (mem_univ o) (sub_self (q o)) ht₁ p
  intro x
  rw [sub_sub_sub_comm]
  exact (r x (mem_univ x)).trans (min_le_left _ _)

end
end YMCS.AnalyticHistory
