import WilsonSpaceSourceLaw
/-!
# A quadrature theorem allowing uniformly varying spatial probes
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)


theorem avg_limit (m : RefinesSpace N) (f : C(Area,ℂ)) :
    Tendsto (fun i => avg (N i) f 0) atTop (𝓝 (∫ v, f v ∂areaLaw)) := by
  have c (i : ℕ) : Continuous (avg (N i) f) := by unfold avg;fun_prop
  have b (i : ℕ) : Integrable (avg (N i) f) areaLaw :=
    (c i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : Tendsto (fun i => ∫ v, avg (N i) f v - avg (N i) f 0 ∂areaLaw) atTop (𝓝 0) := by
    rw [← integral_zero (μ:=areaLaw) (G:=ℂ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖+‖f‖) ?_ (integrable_const _)
      ?_ (Eventually.of_forall (avg_at m f))
    · exact fun i => ((c i).sub continuous_const).aestronglyMeasurable
    exact fun i => Eventually.of_forall fun v => (norm_sub_le _ _).trans
      (add_le_add (avg_bound _ f v) (avg_bound _ f 0))
  simp_rw [integral_sub (b _) (integrable_const _),integral_avg,integral_const,
    probReal_univ,one_smul] at h
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x:=(∫ v, f v ∂areaLaw))).sub h

theorem avg_moving (m : RefinesSpace N) (f : C(Area,ℂ)) {g : ℕ → Area → ℂ}
    (d : TendstoUniformly g f atTop) :
    Tendsto (fun i => avg (N i) (g i) 0) atTop (𝓝 (∫ v, f v ∂areaLaw)) := by
  refine (avg_limit m f).congr_dist ?_
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformly_iff.mp d _ (half_pos e)] with i h
  rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
  refine (avg_perturb _ _ _ (M:=ε/2) ?_).trans_lt (half_lt_self e)
  intro x
  rw [← dist_eq_norm]
  exact (h _).le

#print axioms avg_limit
#print axioms avg_moving
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
