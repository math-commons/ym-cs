import SignedFiveBetaSlope
/-! The logarithmic derivative of the denominator cancels the disconnected insertion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

lemma partition_slope (a : 0 < β) (k : ℤ) (N : Shape) :
    HasDerivAt (fun x => Z N x k)
      (-unscaled β k (fun U : Field N => (Torus.energy U:ℂ))) β := by
  simpa only [Z,unscaled,mul_one,withEnergy] using
    unscaled_slope (F:=fun _ : Field N => 1) a k measurable_const (fun _ => norm_one.le)

lemma mean_slope (a : 0 < β) (k : ℤ) (u : Measurable F) (p : ∀ U, ‖F U‖ ≤ 1) :
    HasDerivAt (fun x => Torus.expectation x k F)
      (Torus.expectation β k F * Torus.expectation β k (fun U : Field N => (Torus.energy U:ℂ)) -
        Torus.expectation β k (withEnergy F)) β := by
  have z := norm_pos_iff.mp (zpos a.le k N)
  have e := (unscaled_slope a k u p).div (partition_slope a k N) z
  have r : (Torus.expectation β k F * Torus.expectation β k
      (fun U : Field N => (Torus.energy U:ℂ)) - Torus.expectation β k (withEnergy F)) =
      (-unscaled β k (withEnergy F) * Z N β k -
        unscaled β k F * -unscaled β k (fun U : Field N => (Torus.energy U:ℂ))) / Z N β k ^ 2 := by
    unfold Torus.expectation unscaled
    field_simp
    ring
  rw [r]
  exact e

end YMCS.Marked.Shell.LocalPhase
end
