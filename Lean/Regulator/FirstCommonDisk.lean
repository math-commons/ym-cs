import ActionBudget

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

open Angular
variable {ρ b : ℝ}

variable {T : Axis → Series Axis} (d : Recipe ρ b T)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1)

variable (p : 0 ≤ ρ) (e : ρ ≤ 1/128) (a : l.val * ρ ≤ 1/6656)


lemma sizes (l : ℕ+) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/128 ∧ l.val * ρ ≤ 1/6656 := by
  refine ⟨min (1/128) ((1/6656)/l.val),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

/-- Uniform analytic continuation of the bare Wilson stationary germ.
The small stationary point is unique on a box at every real input
including the boundary. Its series agrees with every minimizing
branch near the origin. No majorant on the score is a hypothesis. -/
theorem wilson_chart (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ (r t b v : ℝ) (h : 0 < r), 0 < t ∧ t ≤ 1/2 ∧ 0 < b ∧ 0 < v ∧
    ∀ (M : Shape) (β : ℝ), 0 < β →
      Nonempty (Branch l M β τ (fun U => β * Torus.energy U)) ∧
      ∀ B : Branch l M β τ (fun U => β * Torus.energy U),
      ∀ σ, 0 < σ → σ ≤ v → ∃ X, Chart B h.le σ b t X := by
  obtain ⟨r,t,h,p,c,f⟩ := uniform_energy l ht
  obtain ⟨ρ,n,z,k⟩ := sizes l
  obtain ⟨b,a,T,d⟩ := recipe n
  have j : 0 ≤ facePrice (r+r) ρ := by unfold facePrice; positivity
  have i : 0 ≤ mismatchPrice l (r+r) ρ := by unfold mismatchPrice; positivity
  obtain ⟨v,o,g⟩ := f b _ a (fee_pos l h ht j i)
  refine ⟨r,t,b/4,v,h,p,c,by positivity,o,?_⟩
  intro N β hb
  have old := Solved.start (τ := τ) (fine l N) hb
  obtain ⟨B,_⟩ := next_solution old ht hl
  refine ⟨⟨B⟩,?_⟩
  intro Q σ hp he
  obtain ⟨L,u,q⟩ := wilson_density (add_nonneg h.le h.le) d n.le z l N
  obtain ⟨D,y,w⟩ := mismatch_rows (M := N) (add_nonneg h.le h.le) d n.le k
  exact g old Q hp he (joined τ L D) (placeAt l N) (joined_read hb L D (q β hb) w)
    (joined_price L D h ht j i u y)


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
