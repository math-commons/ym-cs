import ProbeNorm
import SeparatedProbes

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

variable {m K : ℝ}

lemma spectral_column (p : 0 < m) (k : 0 < K) (w : Controls m K W)
    (i j : Free l M) (a : Colour.Triple) :
    ‖W.op (probe j a) i‖ ≤ K * ‖a‖ := by
  have b (x) := And.intro ((mul_nonneg p.le (sq_nonneg _)).trans (w x).1) (w x).2
  have e := (Bound.energy_norm W.symm k b (probe j a)).trans
    (mul_le_mul_of_nonneg_left (w (probe j a)).2 k.le)
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [probe,PiLp.norm_single] at e
  exact le_of_sq_le_sq (e.trans_eq (by ring)) (by positivity)

include old in
theorem separated_column (i j : Free l M) (a : Colour.Triple)
    (d : 26 < dist (anchor l M i) (anchor l M j)) :
    ‖W.op (probe j a) i‖ ≤ 3 * l.val *
      ‖Schur.Window.kernel C (i.val.1-j.val.1) j.val.2 i.val.2‖ * ‖a‖ := by
  obtain ⟨hb,hc,_⟩ := Schur.history (tower_properties (data old).2.1).1
  let b := W.op (probe j a) i
  let t := Schur.Window.kernel C (i.val.1-j.val.1) j.val.2 i.val.2
  have y := far_pair old W (apart_probe a b (show 26 < dist (anchor l M j)
    (anchor l M i) by rwa [dist_comm]))
  rw [probe_inner,incoming_mixed hc hb] at y
  change 2 * inner ℝ b b = l.val/β*(2*β*tint a b t) at y
  rw [real_inner_self_eq_norm_sq,show (l.val:ℝ)/β*(2*β*tint a b t) =
    2*l.val*tint a b t by field_simp] at y
  by_cases z : ‖b‖ = 0
  · change ‖b‖ ≤ _
    rw [z]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  have w := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (tint_le a b t))
    (show (0:ℝ) ≤ l.val by positivity)
  change ‖b‖ * ‖b‖ ≤ 3 * l.val * ‖t‖ * ‖a‖ * ‖b‖
  linarith

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
