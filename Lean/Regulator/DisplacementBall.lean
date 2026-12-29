import CompactWilson
import VaryingWeight

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}


open scoped Matrix.Norms.L2Operator

lemma small_motion {η : ℝ} (h : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Colour.Triple, ‖x‖ < d → op.d (Colour.move x) 1 < η := by
  have z : LinkAt (fun x : Colour.Triple => Colour.move x) 0 :=
    Colour.analytic_move contDiffAt_id
  have a : Tendsto Colour.move (𝓝 0) (𝓝 1) := by
    rw [tendsto_subtype_rng,← Colour.move_zero]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (z i j).continuousAt.tendsto
  obtain ⟨d,p,t⟩ := Metric.tendsto_nhds_nhds.mp a η h
  exact ⟨d,p,fun x b => by rw [deq]; exact t (by rwa [dist_zero_right])⟩

def Box (d : ℝ) (Y : Space2 l M) := ∀ j, ‖Y j‖ < d

theorem move_box {η : ℝ} (h : 0 < η) :
    ∃ d, 0 < d ∧ ∀ {l : ℕ+} {M : Shape} {U : Field (fine l M)}, Small (η/2) U →
      ∀ {Y : Space2 l M}, Box d Y → Small η (displace l M U Y.ofLp) := by
  obtain ⟨d,p,t⟩ := small_motion (half_pos h)
  refine ⟨d,p,?_⟩
  intro l M U a Y k e
  rw [displace]
  split
  next => exact (a e).trans (half_lt_self h)
  next w =>
    refine lt_of_le_of_lt (op.triangle _ (U e) _) ?_
    have j : op.d (Colour.move (Y ⟨e,w⟩) * U e) (U e) < η/2 := by
      simpa only [one_mul] using
        (show op.d (Colour.move (Y ⟨e,w⟩) * U e) (1*U e) < η/2 by
          rw [op.right]; exact t _ (k _))
    exact (add_lt_add j (a e)).trans_eq (add_halves η)

lemma offset_norm {d m K : ℝ} {F : Space2 l M → ℝ} {W : Form F}
    (p : 0 < d) (hm : 0 < m) (h : Controls m K W) {t : ℝ} {X : Modes l M}
    (a : t^2 * ‖(WithLp.toLp 2 X : Space2 l M)‖^2 < m*d^2) :
    Box d (offset W t X) := by
  have e := (h (offset W t X)).1
  rw [form_square] at e
  have u := lt_of_mul_lt_mul_left (e.trans_lt a) hm.le
  have s : ‖offset W t X‖ < d := by nlinarith
  exact fun i => lt_of_le_of_lt (PiLp.norm_apply_le _ i) s

lemma box_change {d : ℝ} {Y : Space2 l M} (a : Box d Y) (g : Frames M) :
    Box d (change l M g Y) := by
  intro i
  exact ((high l M g i).norm_map (Y i)).trans_lt (a i)


end
end YMCS.Torus.Vacuum.Slice
