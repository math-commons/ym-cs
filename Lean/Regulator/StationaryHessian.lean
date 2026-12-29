import CompactTree
import MismatchVariation
import SchurInterval
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! A position-space result for a genuinely compact block. Work with
the action including its coupling and normalized to vanish at identity.
Testing the minimizing germ against compact curves suffices. No
expansion of that germ through second order is required. -/

theorem joint_low {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
    (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (v : Tangent M) (u : Tangent (Cells.fine l M)) :
    form (β/l.val) (Schur.step l M τ C) v ≤ joint l M β τ C v u := by
  obtain ⟨hb,hc,_⟩ := Schur.history r
  refine sum_le_sum fun i _ => ?_
  rw [Schur.physical hb ht]
  exact Schur.bound ht hc β _ _

theorem comparison_curve {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)}
    (r : Schur.History (Cells.fine l M) β C) (ht : 0 < τ)
    (v : Tangent M) :
    ∃ (U : ℝ → Field (Cells.fine l M)) (w : Tangent (Cells.fine l M)),
      atIdentity U w ∧ (∀ t, OnTree l M (U t)) ∧
      joint l M β τ C v w = form (β/l.val) (Schur.step l M τ C) v := by
  choose u hu using fun i => (Schur.real_minimum r ht (real_data v i)).1
  obtain ⟨U,w,hw,hT,e⟩ := realize (u := u)
    (fun i => (hu i).1) (fun i => (hu i).2.1)
  refine ⟨U,w,hw,hT,?_⟩
  unfold joint
  rw [e]
  exact sum_congr rfl fun i _ => (hu i).2.2

/-- All the hypotheses here concern the real nonlinear minimization.
The only competing curves needed are on the original slice through
identity. In particular there are no Fourier hypotheses. -/
structure Branch (l : ℕ+) (M : Shape) (β τ : ℝ) (A : Field (Cells.fine l M) → ℝ) where
  center : Field M → Field (Cells.fine l M)
  smooth : ∀ (V : ℝ → Field M) v, atIdentity V v →
    ∃ u, atIdentity (fun t => center (V t)) u
  tree : ∀ (V : ℝ → Field M) v, atIdentity V v →
    ∀ᶠ t in 𝓝 (0:ℝ), OnTree l M (center (V t))
  compare : ∀ (V : ℝ → Field M) v, atIdentity V v →
    ∀ (U : ℝ → Field (Cells.fine l M)) w, atIdentity U w → (∀ t, OnTree l M (U t)) →
      ∀ᶠ t in 𝓝 (0:ℝ), charge l M β τ A (V t) (center (V t)) ≤ charge l M β τ A (V t) (U t)

namespace Branch

variable {β τ : ℝ} {C : Schur.Cov (Cells.fine l M)} {A : Field (Cells.fine l M) → ℝ}
    (B : Branch l M β τ A)

def output (V : Field M) := charge l M β τ A V (B.center V)

theorem identification (r : Schur.History (Cells.fine l M) β C)
    (ht : 0 < τ) (ha : expands A β C)
    {V : ℝ → Field M} {v : Tangent M} (hv : atIdentity V v)
    {u : Tangent (Cells.fine l M)} (hu : atIdentity (fun t => B.center (V t)) u) :
    joint l M β τ C v u = form (β/l.val) (Schur.step l M τ C) v := by
  refine le_antisymm ?_ (joint_low r ht v u)
  obtain ⟨U,w,hw,hT,e⟩ := comparison_curve r ht v
  rw [← e]
  refine le_of_tendsto_of_tendsto (joint_limit ha τ hu hv) (joint_limit ha τ hw hv) ?_
  have cmp := B.compare V v hv U w hw hT
  filter_upwards [cmp.filter_mono nhdsWithin_le_nhds] with t h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (sq_nonneg t)

theorem expansion (r : Schur.History (Cells.fine l M) β C)
    (ht : 0 < τ) (ha : expands A β C) :
    expands B.output (β/l.val) (Schur.step l M τ C) := by
  intro V v hv
  obtain ⟨u,hu⟩ := B.smooth V v hv
  rw [← B.identification r ht ha hv hu]
  exact joint_limit ha τ hu hv

theorem per_color (r : Schur.History (Cells.fine l M) β C)
    (ht : 0 < τ) (ha : expands A β C)
    {V : ℝ → Field M} {v : Tangent M} (hv : atIdentity V v)
    {u : Tangent (Cells.fine l M)} (hu : atIdentity (fun t => B.center (V t)) u)
    (i : Axis) :
    (Cells.grid l M).slice (components u i) ∧
    Schur.block β τ C (components v i) (components u i) =
      Schur.value (β/l.val) (Schur.step l M τ C) (components v i) := by
  obtain ⟨hb,hc,_⟩ := Schur.history r
  refine ⟨tree_tangent hu (B.tree V v hv) i,?_⟩
  have e := B.identification r ht ha hv hu
  have low (j) : Schur.value (β/l.val) (Schur.step l M τ C) (components v j) ≤
      Schur.block β τ C (components v j) (components u j) := by
    rw [Schur.physical hb ht]
    exact Schur.bound ht hc β _ _
  exact ((sum_eq_sum_iff_of_le (fun j _ => low j)).mp e.symm i (mem_univ _)).symm

end Branch

end
end YMCS.Torus.Vacuum
