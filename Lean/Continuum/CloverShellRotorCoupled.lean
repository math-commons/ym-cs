import CloverShellRotorIncident
/-! The diameter-weighted absolute row verifies the signed deletion hypothesis for the physical interaction. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

open YMCS.CountableRows YMCS.Ward.Path
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {w v : Free l M → ℝ} {K : ℝ}

open ProbabilityTheory

lemma coupled_at (h : Anchored s C D₀) (t : Tuning s C P)
    (a : Growth l M (rateOut s) w) (z : amplitude P ≤ 1/10)
    (ind : iIndepFun (fun i (X : Modes l M) => X i) μ) :
    Coupled μ (field (vertices s D₀) P) w (2*amplitude P) := by
  have r := vertex_row s D₀ h t
  have y := weighted_row s D₀ h t
  refine ⟨model_at _ _ r (by linarith) ind,?_⟩
  intro A i _
  obtain ⟨u,d⟩ := touch_bound _ _ y A i
  have q : Weighted μ (A.erase i) w (w i)
      (fun X => ∑' j, incident (vertices s D₀) P A i j X) (amplitude P) :=
    (Weighted.sum (u.hasSum.mul_right _) (incident_width r a A i)).mono
      ((mul_le_mul_of_nonneg_right d (factor_pos P).le).trans (amplitude_bound P))
  refine ⟨_,?_,erase_field _ _ r A i⟩
  convert q.gain (by linarith) using 1
  congr 1
  exact Subsingleton.elim _ _

theorem coupled_product (h : Anchored s C D₀) (t : Tuning s C P)
    (a : Growth l M (rateOut s) w) (z : amplitude P ≤ 1/10) (b : ∀ i, 1 ≤ v i*w i) :
    Separates (balls l M (P.δ/P.t)) w v (field (vertices s D₀) P univ) := by
  letI := YMCS.Conditioned.prob (volume : Measure Colour.Triple)
    (div_pos (P.tp.trans_le P.td) P.tp)
  unfold balls YMCS.Conditioned.product
  have ind := iIndepFun_pi (μ := fun _ : Free l M =>
    YMCS.Conditioned.law (volume : Measure Colour.Triple) (P.δ/P.t)) (X := fun _ => id)
    (fun _ => aemeasurable_id)
  intro f g d b₀ p q u r j y
  exact (coupled_at h t a z ind).cov (by linarith) a.1 b u r j y

end
end YMCS.Torus.Vacuum.Comparison
