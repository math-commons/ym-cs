import SignedFiveOverlay
/-! Keep the same realization of the prediction noise for all outgoing marks. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

def frozen (l : ℕ+) (W : Field M) (f : Comparison.Test M) (U : Field (Cells.fine l M)) : ℂ :=
  f.w (W * Vacuum.predict l M U)

def quiet (W : Field M) (ρ : ℝ) := ∀ e, Vacuum.defect (W e) ≤ ρ

lemma low_of_quiet {W : Field M} (h : quiet W ρ) (U : Field (Cells.fine l M)) :
    LowNoise U (W * Vacuum.predict l M U) ρ := by
  intro e
  rw [mul_inv_cancel_right]
  exact h e

lemma Facial.frozen_box (h : Facial x f) (l : ℕ+) (W : Field M) :
    Box (spanFine l) (shiftedTo (root l x) (frozen l W f)) := by
  refine ⟨?_,fun U => ?_,?_⟩
  · exact Complex.continuous_ofReal.measurable.comp (f.meas.comp
      (measurable_const.mul ((meas_predict l M).comp (slide_law _).measurable)))
  · rw [shiftedTo,frozen,Complex.norm_real,Real.norm_of_nonneg (f.lo _)]
    exact f.hi _
  intro U V e
  have a : RoomAt (root l x) (reachFace l) (reach l) (Cells.start l x) :=
    (central _ _).weaken (Nat.le_add_left _ _)
  change Agree (spanFine l) U V at e
  unfold shiftedTo frozen
  refine congrArg Complex.ofReal (h _ _ ?_ ?_)
  · intro i
    simp only [Pi.mul_apply,a.predict e]
  intro i j
  simp only [Pi.mul_apply,(next_start x i).predict e]

lemma Forces.frozen_rare (h : Forces x t f) (b : 0 ≤ t) {W : Field M}
    (a : quiet W (portion l*t)) :
    Rare (spanFine l) (portion l*t) (shiftedTo (root l x) (frozen l W f)) := by
  intro U e
  by_contra! d
  let V := slide (root l x) U
  have z : f.w (W * Vacuum.predict l M V) ≠ 0 := fun p => e (by
    change ((f.w (W * Vacuum.predict l M V)):ℂ) = 0
    rw [p,Complex.ofReal_zero])
  obtain ⟨i,j,w⟩ := h _ z
  have u := mul_nonneg (portion_pos l).le b
  exact (not_lt_of_ge ((one_face (low_of_quiet a V) u x
    (nearby_faces U _ u d.le) i j).trans_eq (allocated l b))) w

end YMCS.Marked.Shell.LocalPhase
end
