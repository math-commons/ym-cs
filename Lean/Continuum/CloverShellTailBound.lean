import CloverShellTailReduce
/-! The new signed scalar law restricted on every grid has small weighted failure cost with its own variation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {Y : Field N → ℂ} {f : Comparison.Test N}

lemma Channel.trim_last (A : Channel N M) (t : ℝ) (T : Field N → ℂ) :
    eventCost (Forest.exterior M t) ((A.trim t).send T) ≤
      eventCost (Forest.exterior M t) (A.send T) := by
  cases A with
  | stay => exact le_rfl
  | @step l M s B c hs =>
    refine le_trans (le_of_eq ?_) (event_pos _ _)
    unfold eventCost
    refine (integral_eq_zero_of_ae (Eventually.of_forall fun V => ?_))
    by_cases b : V ∈ Laws.flatSet M t
    · have y : Forest.flat t V := b
      simp [Forest.exterior,Comparison.Test.restrict,y]
    simp [zero_out c hs B T b]

lemma Enclosed.six (e : Enclosed p ρ F W A) (a : 0 < ρ) (v : 0 ≤ F) :
    (A.trim p.r₀).charged (Forest.rejectionRate l ρ) W F +
      terminalFactor l ρ F * total (A.send W.a - (A.trim p.r₀).send W.a) ≤
        6 * allowance l ρ F * ‖W.trace‖ := by
  have h : 0 ≤ Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  refine (A.transport W p.r₀ h v).trans ?_
  unfold Channel.masks
  linarith only [e.1 .before,e.1 .reject,e.1 .after]

theorem Enclosed.masked (e : Enclosed p ρ F W A) (a : 0 < ρ) (v : 0 ≤ F)
    (h : 6 * allowance l ρ F ≤ allowance l (ρ/2) F) :
    ∃ J, (A.trim p.r₀).send W.a = J.a ∧ Guarded p (ρ/2) F W J (A.trim p.r₀) := by
  obtain ⟨_,J,_,_,b,_⟩ := (A.trim p.r₀).evolve W
  have y : (A.trim p.r₀).send W.a = J.a := b
  have g : Forest.rejectionRate l (ρ/2) ≤ Forest.rejectionRate l ρ := by
    unfold Forest.rejectionRate
    gcongr
    linarith
  refine ⟨J,y,⟨?_,?_⟩⟩
  · have t := e.six a v
    exact ((A.trim p.r₀).charged_mono W g v).trans
      ((le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (total_pos _))).trans
        (t.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  change eventCost _ J.a ≤ _
  rw [← y]
  have u : allowance l ρ F ≤ allowance l (ρ/2) F :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 6)).trans h
  exact (A.trim_last _ _).trans (e.2.trans (mul_le_mul_of_nonneg_right u (norm_nonneg _)))

end MarkFlow

end YMCS.Marked.Shell
end
