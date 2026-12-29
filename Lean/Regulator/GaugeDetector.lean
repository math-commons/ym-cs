import GramAnalytic
import GaugeWitness
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {M : Shape}


def detector (U V : Field M) : ℝ := gramTest (interlink U V)

theorem gauge_test (U V : Field M) : Equivalent U V ↔ detector U V = 0 :=
  (gauge_kernel U V).trans (gram_zero _).symm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E}

theorem detector_analytic {U V : E → Field M}
    (h : FieldAt U p) (k : FieldAt V p) :
    ContDiffAt ℝ ω (fun x => detector (U x) (V x)) p := by
  refine gram_analytic ?_
  intro z
  refine contDiffAt_pi.mpr fun e => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  change ContDiffAt ℝ ω (fun x => (_ * (U x e).val - (V x e).val * _ : Block) i j) p
  simp only [Matrix.sub_apply,Matrix.mul_apply]
  exact (ContDiffAt.sum fun a _ => contDiffAt_const.mul (h e a j)).sub
    (ContDiffAt.sum fun a _ => (k e i a).mul contDiffAt_const)

theorem gauge_continue {U V : E → F → Field M} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x y, ‖x‖ < r → ‖y‖ < s → FieldAt (U x) y ∧ FieldAt (V x) y ∧
      FieldAt (fun z => U z y) x ∧ FieldAt (fun z => V z y) x)
    (c : ∀ᶠ x in 𝓝 (0:E), ∀ᶠ y in 𝓝 (0:F), Equivalent (U x y) (V x y))
    {x : E} {y : F} (p : ‖x‖ < r) (q : ‖y‖ < s) : Equivalent (U x y) (V x y) := by
  apply (gauge_test _ _).mpr
  refine YMCS.SeriesGradient.continue_product
    (u := fun a b => detector (U a b) (V a b)) (v := fun _ _ => 0) hr hs ?_ ?_ p q
  · intro a b ha hb
    obtain ⟨u,v,w,t⟩ := h a b ha hb
    exact ⟨detector_analytic u v,contDiffAt_const,detector_analytic w t,contDiffAt_const⟩
  filter_upwards [c] with a ca
  filter_upwards [ca] with b cb
  exact (gauge_test _ _).mp cb

end
end YMCS.Torus.Vacuum.Slice.Continuation
