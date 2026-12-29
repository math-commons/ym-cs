import ColumnMoment

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
namespace ResponseKernel
open Schur.Window
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (old : Solved τ (fine l M) β C A)
    (W : Form (bare l M τ (normalizedAction β A) 1 1))

open Real

/-- No moment bound on any intermediate Hessian is required. -/
theorem vacuum_moment (l : ℕ+) {τ m K : ℝ} (ht : 0 < τ) (p : 0 < m) (k : 0 < K) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A →
      ∀ W : Form (bare l M τ (normalizedAction β A) 1 1),
        Controls m K W → Moment (anchor l M) W.op γ D := by
  obtain ⟨a,B,r,b,e⟩ := spatial_kernel ht
  let g : ℝ := a*l.val
  let H : ℝ := 3*l.val*B
  have u : 0 < g := by unfold g; positivity
  have v : 0 < H := by unfold H; positivity
  have h := shell_pos l (half_pos u)
  refine ⟨g/2,highShell l (g/2) * (K*exp (g*26)+H),half_pos u,by positivity,?_⟩
  intro M β C A old W w
  apply sum_columns (half_pos u) (by positivity)
  intro i j c
  refine combine_costs u k v (norm_nonneg _) (spectral_column W p k w i j c) (fun z => ?_)
  have y := e (data old).1 j.val.1 i.val.1 j.val.2 i.val.2
  refine (separated_column old W i j c z).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y
      (show 0 ≤ 3*(l.val:ℝ) by positivity)) (norm_nonneg _)).trans_eq ?_)
  rw [anchor,anchor,scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  have d (t : ℝ) : -g * (1/l.val*t) = -a*t := by
    unfold g
    field_simp
  rw [d]
  unfold H
  ring

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
