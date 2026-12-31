import ParityTailNull
/-!
# A bounded representative on the stopping grid, independent of the Schur orbit
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate RealInnerProductSpace
namespace YMCS.Curvature.Block
open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β τ : ℝ} {C D : Schur.Cov M}

def project (x : Fields M) : Terminal 1 (Schur.wilson M) :=
  (feature 1 (Schur.wilson M)).rangeRestrict x

def representative (x : Fields M) := terminal 1 (Schur.wilson M) (project x)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def mapCost (b : E →L[ℝ] F) := ‖b‖^2

theorem cost_bound (b : E →L[ℝ] F) (x : E) : ‖b x‖^2 ≤ mapCost b * ‖x‖^2 := by
  rw [mapCost,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (b.le_opNorm x) _

end
def sectionCost (M : Shape) := mapCost (E:=Terminal 1 (Schur.wilson M)) (F:=Fields M)
  (terminal 1 (Schur.wilson M))

theorem project_energy (x : Fields M) : ‖project x‖^2 = curvatureEnergy x := by
  change ‖feature 1 (Schur.wilson M) x‖^2 = _
  rw [← real_inner_self_eq_norm_sq,feature_metric (Schur.wilson_pos _),
    metric_wilson zero_le_one,one_mul]

theorem representative_null (x : Fields M) :
    curvatureEnergy (representative x - x) = 0 := by
  rw [← (metric_zero_iff (Schur.wilson_pos M) zero_lt_one _),
    ← feature_metric (Schur.wilson_pos _),map_sub,representative,terminal_feature]
  change ⟪feature 1 (Schur.wilson M) x - feature 1 (Schur.wilson M) x,
    feature 1 (Schur.wilson M) x - feature 1 (Schur.wilson M) x⟫ = 0
  simp

theorem representative_bound (x : Fields M) :
    ‖representative x‖^2 ≤ sectionCost M * curvatureEnergy x := by
  rw [← project_energy]
  exact cost_bound (E:=Terminal 1 (Schur.wilson M)) (F:=Fields M) _ (project x)

theorem terminal_size (r : Schur.Orbit τ M β C) (ht : 0 < τ)
    (z : Terminal β C) (hz : ‖z‖ ≤ 1) :
    β * ‖representative (terminal β C z)‖^2 ≤ sectionCost M / Schur.floorMetric τ := by
  have h := (Schur.history (r.history ht)).1
  have p := Schur.floor_pos ht
  have a : 0 ≤ sectionCost M := by unfold sectionCost mapCost; exact sq_nonneg _
  have b := (terminal_control r ht z).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [one_pow] at b
  apply (le_div_iff₀ p).mpr
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (representative_bound _) h.le) p.le).trans ?_
  rw [show ∀ x : ℝ, β * (sectionCost M * x) * Schur.floorMetric τ =
    sectionCost M * (Schur.floorMetric τ * β * x) by intro x; ring]
  exact mul_le_of_le_one_right a b

#print axioms representative_null
#print axioms terminal_size
end YMCS.Curvature.Block
end
