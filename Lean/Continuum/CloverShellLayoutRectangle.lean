import CloverShellLayoutLipschitz
/-! Three telescoped comparisons between any two moving tori, at the same coupling and spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

variable (G H : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem rectangle_change (k : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ‖armMean S A E k (diag 0) q - armMean T G H k (diag 0) q‖ ≤
        K*(armDistance S T q + armDistance A G q + armDistance E H q) := by
  obtain ⟨B,b,u⟩ := one_period S T A E k
  obtain ⟨C,c,v⟩ := one_period A G E T k
  obtain ⟨D,d,w⟩ := one_period E H T G k
  let K := B+C+D
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [u,v,w] with q a x y
  have t : ‖armMean T A E k (diag 0) q - armMean T G E k (diag 0) q‖ ≤ C*armDistance A G q := by
    rw [show (0:Axis) = cyc 2 by decide,arm_cycle,arm_cycle]
    exact x _
  have z : ‖armMean T G E k (diag 0) q - armMean T G H k (diag 0) q‖ ≤ D*armDistance E H q := by
    rw [show (0:Axis) = cyc (cyc 1) by decide,arm_cycle T G E,arm_cycle T G H,
      arm_cycle G E T,arm_cycle G H T]
    exact y _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (armMean T G E k (diag 0) q) _).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (armMean T A E k (diag 0) q) _).trans ?_)
    (z.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (armDist_pos _ _ _)))
  exact add_le_add ((a _).trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (armDist_pos _ _ _)))
    (t.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (armDist_pos _ _ _)))

end Unpaired

end YMCS.Marked.Shell
end
