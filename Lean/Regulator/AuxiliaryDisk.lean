import TestInputs

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

variable (ht : 0 < τ)

variable {J₁ K₁ : ℝ} (N : Lift l M)
namespace Inputs

def concentrated {N : Shape} (t : ℝ) (T : OutputSeries N) : Dens N :=
  fun i => if i = 0 then (t^2)⁻¹ • T else 0

lemma concentrated_read {N : Shape} {A : Field N → ℝ} {T : OutputSeries N}
    (v : YMCS.LocalTaylor.Realizes (fun u => (normalizedAction β A (lift (assemble N u)):ℂ)) t T) :
    Describes t β A (concentrated t T) := by
  filter_upwards [boxes] with u hu
  rw [SeriesGradient.total,sum_eq_single 0]
  · rw [concentrated,if_pos rfl,eval_eq _ _ hu,map_smul,v]
    simp only [normalized,atField,map_smul,
      Complex.real_smul,Complex.ofReal_mul]
  · intro i _ j
    rw [concentrated,if_neg j,eval_eq _ _ hu,map_zero]
  simp

include old in
theorem tiny :
    ∃ a, 0 < a ∧ ∀ t, 0 ≤ t → t ≤ a → ∃ G, Describes t β A G := by
  let f := fun u => (normalizedAction β A (lift (assemble (fine l M) u)):ℂ)
  have k : ContDiffAt ℝ ω (A ∘ lift) (assemble (fine l M) 0) := by
    rw [map_zero]
    exact (data old).2.2.1
  have d : ContDiffAt ℝ ω f 0 := Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((k.comp _ (assemble (fine l M)).contDiff.contDiffAt).div_const β)
  have z : f 0 = 0 := by
    simp [f,normalizedAction,lift_zero,(tower_properties (data old).2.1).2.2.1]
  obtain ⟨R,p,g⟩ := YMCS.LocalTaylor.small_cube d z one_pos
  refine ⟨R,p,?_⟩
  intro t s e
  obtain ⟨T,_,j⟩ := g t s e
  exact ⟨_,concentrated_read j⟩

include old in
theorem auxiliary (w : 0 < b) (a : 0 < δ) (f : 1 ≤ R) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ R*ρ ≤ δ/2 ∧ ∃ G, Describes (ρ*b) β A G := by
  obtain ⟨d,p,q⟩ := tiny old
  have h : 0 < R := by linarith
  let ρ := min 1 (min ((δ/2)/R) (d/b))
  have g : 0 < ρ := by unfold ρ; positivity
  have n : ρ ≤ (δ/2)/R ∧ ρ ≤ d/b := le_min_iff.mp (min_le_right _ _)
  refine ⟨ρ,g,min_le_left _ _,?_,q _ (by positivity) ((le_div_iff₀ w).mp n.2)⟩
  rw [mul_comm]
  exact (le_div_iff₀ h).mp n.1

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
