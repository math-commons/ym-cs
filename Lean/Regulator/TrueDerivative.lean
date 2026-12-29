import JointEnergy

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)


def response (B : Branch l M β τ A) := fderiv ℝ (selected B) 0

def vacuumQ (l : ℕ+) (M : Shape) (β τ : ℝ) (C : Schur.Cov (fine l M))
    (v : Tangent M) (X : Space2 l M) := joint l M β τ C v (vel (fill X))

lemma vel_fill_zero : vel (fill (0:Space2 l M)) = 0 := by
  rw [fill_zero]
  funext i
  ext j k
  fin_cases j <;> fin_cases k <;> simp [vel,algebra]

lemma ray_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    HasDerivAt (fun t : ℝ => t • x) x 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const x

include old ht in
theorem actual_minimum (v : Space M) (Y : Space2 l M) :
    vacuumQ l M β τ C (vel v) (response B v) ≤ vacuumQ l M β τ C (vel v) Y := by
  obtain ⟨o,r,h,_⟩ := data old
  have d := (stationary_branch B r o ht h).1.differentiableAt (by simp)
  have b : HasDerivAt (fun t : ℝ => selected B (t • v)) (response B v) 0 := by
    have b₀ : HasFDerivAt (selected B) (response B) ((0:ℝ) • v) := by
      simpa only [zero_smul,response] using d.hasFDerivAt
    exact b₀.comp_hasDerivAt 0 (ray_linear v)
  have a := filled_jet (g := fun t : ℝ => selected B (t • v))
    (by rw [zero_smul,selected_zero]) b
  have y := filled_jet (g := fun t : ℝ => t • Y) (zero_smul _ Y) (ray_linear Y)
  have z := lift_jet (x := fun t : ℝ => t • v) (zero_smul _ v) (ray_linear v)
  have j := (tower_properties r).2.2.2
  refine le_of_tendsto_of_tendsto (joint_limit j τ a z) (joint_limit j τ y z) ?_
  have p : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear v).continuousAt.tendsto
  have e := B.compare _ _ z _ _ y (fun _ => raw_tree_point _)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e,
    mem_nhdsWithin_of_mem_nhds (p.eventually (selected_point B))] with t ht hp
  rw [hp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (sq_nonneg _)


end
end YMCS.Torus.Vacuum.Slice
