import StripCutWordBandEarly
/-! The first three positive separations test an actual UV slope. A lower bound on this slope is necessary for a surviving signal. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma early_sum (P : WilsonSlice.Mat H.J) (m : ℕ) (r : 0 < s) :
    edgeSum H P m s (s-1) - edgeSum H P m s (2*s-1) ≤
      s*(edgeSum H P m s 0 - edgeSum H P m s 1) := by
  simp only [edgeSum,total,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub,← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (early_point (power_nn _) (power_nn _) r) (weight_nonneg _ _ _)

lemma early_lattice (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    let F := lattice β k j u m s
    F (s-1)-F (2*s-1) ≤ localSlope s F := by
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  dsimp only [localSlope]
  rw [e.edge m (by omega : 0 ≤ 4*s-1) r,e.edge m (by omega : 1 ≤ 4*s-1) r,
    e.edge m (by omega : 2*s-1 ≤ 4*s-1) r,e.edge m (by omega : s-1 ≤ 4*s-1) r,
    ← sub_div,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (early_sum P m r) (e.pos p _ _ _).le

theorem necessary (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    exactValue β k u m (s-1) s 3 0 - exactValue β k u m (s-1) s 2 1 ≤
      localSlope s (short β k u m s) := by
  have a := short_limit p k u m s
  have v := le_of_tendsto_of_tendsto ((a (s-1)).sub (a (2*s-1)))
    (((a 0).sub (a 1)).const_mul (s:ℝ)) (.of_forall fun j => early_lattice p k j u m r)
  refine le_trans (le_of_eq ?_) v
  unfold short exactValue
  congr 4 <;> omega

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
