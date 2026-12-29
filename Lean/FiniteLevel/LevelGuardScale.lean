import LevelGuardReturn
/-!
# Compatible positive small-face and mismatch thresholds for any fixed output cap
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


theorem lower (l : ℕ+) (p : 0 < s) (y : 0 < r) :
    ∃ z : ℝ, 0 < z ∧ z < s ∧ z < r ∧ (coarseLimit l z z)^2/2 < s := by
  have h : Continuous (fun z => (coarseLimit l z z)^2/2) := by
    unfold coarseLimit mismatchLimit legPrice
    fun_prop
  have v : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), (coarseLimit l z z)^2/2 < s :=
    h.continuousAt.eventually (gt_mem_nhds (by simpa [coarseLimit,mismatchLimit,legPrice] using p))
  have e : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z < s ∧ z < r ∧ (coarseLimit l z z)^2/2 < s :=
    (eventually_lt_nhds p).and ((eventually_lt_nhds y).and v)
  exact (eventually_mem_nhdsWithin.and
    (show ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < s ∧ z < r ∧ (coarseLimit l z z)^2/2 < s
      from e.filter_mono nhdsWithin_le_nhds)).exists

theorem shrink {W : Comparison.Window l M} (h : Forward W.cut r r) (y : s ≤ r) :
    Forward W.cut s s :=
  fun U V f n => h U V (fun x i j => (f x i j).trans y) (fun e => (n e).trans y)

#print axioms lower
#print axioms shrink

end YMCS.Level.Noise
