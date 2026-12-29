import RectLogCont
import TiltPhase
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.SignedCover.TiltDisk
variable (a : Rect M N)
variable {X : Type} [TopologicalSpace X] {U₁ : X → Field M}

theorem Rect.log_family (h : Tall m M) (u : 4 ≤ m)
    (c : Continuous U₁) (p : ∀ i, Close width (U₁ i)) :
    YMCS.SignedCover.TiltDisk.Lifted 1 (tailCost N m)
      (fun x => (1-mixed (U₁ x)).det^a.degree)
      (fun x => (1-mixed (a.copy (U₁ x))).det) := by
  have q (x) : Close width (a.copy (U₁ x)) := fun i => p x (a.project i.1,i.2)
  have t : Continuous (fun x => a.copy (U₁ x)) :=
    continuous_pi fun i => (continuous_apply _).comp c
  refine ⟨fun x => (a.degree:ℂ)*logdet (mixed (U₁ x)) - logdet (mixed (a.copy (U₁ x))),
    (continuous_const.mul (mixed_cont c p)).sub (mixed_cont t q),fun x => ?_⟩
  dsimp only
  have e : 2*(m/4)+1 ≤ m := by omega
  have y := a.close_log (n := m/4) (fun i => e.trans (h i)) (p x)
  refine ⟨y.trans ?_,?_⟩
  · unfold tailCost
    rw [mul_right_comm]
    have := sub_pos.mpr ratio_lt
    have := count_pos N
    exact mul_le_mul_of_nonneg_left (fall u) (by positivity)
  rw [← exp_logdet (mixed_small (p x)),← exp_logdet (mixed_small (q x)),mul_one,
    ← Complex.exp_add,add_sub_cancel,Complex.exp_nat_mul]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
