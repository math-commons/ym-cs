import SignedFiveAcceptedFive
/-! Same continuum diagnostics with core-restricted histories on a single sequence. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

theorem Reliable.five_limits (a : Reliable k R) (v : 0 < s) (p : Candidate 1 k P) :
    Tendsto (fun q => Five.delta (fiveAccepted k R q)) (Five.base 1 s)
      (𝓝 (Five.delta (Five.box P s))) ∧
    Tendsto (fun q => Real.exp (Five.logB (fiveAccepted k R q))) (Five.base 1 s)
      (𝓝 (Real.exp (Five.logB (Five.box P s)))) := by
  obtain ⟨_,d₀,h₀⟩ := Five.raw_limits one_pos p one_pos v
  have d₁ := (a.five_delta v).add d₀
  have h₁ := (a.five_logB v).rexp.mul h₀
  rw [zero_add] at d₁
  rw [Real.exp_zero,one_mul] at h₁
  exact ⟨d₁.congr fun q => sub_add_cancel _ _,h₁.congr fun q => by
    simp only [← Real.exp_add,sub_add_cancel]⟩

def testGrid (o : ℕ+) (θ s : ℝ) := rungGrid o θ (cell s s s)

def sequenceBox (k : ℤ) (R : Selection) (o : ℕ+) (θ s : ℝ) (d : ℕ) :=
  fiveAccepted k R (testGrid o θ s d)

theorem sequence_limits (a : Reliable k R) (v : 0 < s) (p : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 ≤ θ) (b₀ : θ < 1) :
    Tendsto (fun d => Five.delta (sequenceBox k R o θ s d)) atTop
      (𝓝 (Five.delta (Five.box P s))) ∧
    Tendsto (fun d => Real.exp (Five.logB (sequenceBox k R o θ s d))) atTop
      (𝓝 (Real.exp (Five.logB (Five.box P s)))) := by
  have z := rung_grid_limit w t₀ b₀ (cell_live v v v)
  have e := a.five_limits v p
  exact ⟨e.1.comp z,e.2.comp z⟩

end YMCS.Marked.Shell.LocalPhase
end
