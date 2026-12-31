import ParityLiftHigh
import ParityPhaseHigh
/-!
# Pointwise decay of the actual Gaussian high lift
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}

open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData ScoreRows.Propagation
open Retained
variable {γ D : ℝ} (v : Passage r X z ρ) (T : v.Core)

structure Spatial (p : Setup l τ 1) (γ D : ℝ) : Prop where
  live : 0 < γ
  slow : γ ≤ p.s₂.r
  pos : 0 < D
  roots : ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (Cells.fine l M)}
    {A : Field (Cells.fine l M) → ℝ},
    Solved τ (Cells.fine l M) β C A → Branch l M β τ A →
    ∀ W : Form (Slice.bare l M τ (normalizedAction β A) 1 1),
      Moment (anchor l M) (YMCS.HighForm.root W.symm) γ D

theorem spatial_exists (p : Setup l τ 1) (ht : 0 < τ) : ∃ γ D, Spatial p γ D := by
  obtain ⟨α,E,u,k⟩ := Conversion.simultaneous_roots l ht
  have q := lt_min u p.s₂.disk.data.pos
  refine ⟨_,max E 1,q,min_le_right _ _,lt_max_of_lt_right zero_lt_one,?_⟩
  intro M β C A old B W
  obtain ⟨H,m,_⟩ := (k _ q (min_le_left _ _)).1 old B
  rw [form_unique W H]
  intro i x y b
  have h := (norm_nonneg _).trans (b i)
  simp at h
  exact (m i x y b).trans (mul_le_mul_of_nonneg_right (le_max_left E 1) h)

variable (s : Spatial p γ D)
include s

theorem Spatial.plain : BoundedHigh l τ D := by
  intro M β C A old B W Y i
  exact s.roots old B W i _ ‖Y‖ fun j => (norm_le_pi_norm Y j).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg s.live.le dist_nonneg)))

theorem root_fall (Y : Modes l v.w.M) (j : Free l v.w.M) (e : ∀ i, i ≠ j → Y i = 0)
    (b : ‖Y j‖ ≤ 1) (i : Free l v.w.M) :
    ‖(Slice.offset T v.w.ε Y) i‖ ≤ v.w.ε * (D * exp (-γ *
      dist (anchor l v.w.M i) (anchor l v.w.M j))) := by
  obtain ⟨_,old⟩ := v.w.edge.solved
  rw [Slice.offset,root_eq (v.form T) T (v.same_op T).symm,PiLp.smul_apply,
    norm_smul,Real.norm_eq_abs,abs_of_pos v.w.he]
  refine mul_le_mul_of_nonneg_left (s.roots old v.w.D (v.form T) i _ _ ?_) v.w.he.le
  intro k
  change ‖Y k‖ ≤ _
  by_cases u : k = j
  · subst k
    rw [neg_mul,← exp_add,add_neg_cancel,Real.exp_zero]
    exact b
  rw [e _ u,norm_zero]
  positivity

#print axioms spatial_exists
#print axioms Spatial.plain
#print axioms root_fall
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
