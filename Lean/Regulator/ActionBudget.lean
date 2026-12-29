import ActionRows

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


def fee (l : ℕ+) (r τ K D : ℝ) :=
  highShell l r * (l.val * K) + highShell l r * (τ⁻¹ * D)

lemma fee_pos (l : ℕ+) (g : 0 < r) (ht : 0 < τ) (k : 0 ≤ K) (z : 0 ≤ D) :
    0 ≤ fee l r τ K D := by
  have x := shell_pos l g
  unfold fee
  positivity

theorem joined_price (L : Densities l M) (N : Mismatches l M)
    (g : 0 < r) (ht : 0 < τ) (k : 0 ≤ K) (z : 0 ≤ D)
    (u : ∀ i, cost (w (marks l M) (add_nonneg g.le g.le) {scaledSite l i.1}) (L i) ≤ K)
    (v : ∀ i, cost (w (marks l M) (add_nonneg g.le g.le) {corner l M i.1}) (N i) ≤ D) :
    AnchoredCost (joined τ L N) g.le (fee l r τ K D) (placeAt l M) := by
  have h := shell_cost (M := M) (l := l) id Function.injective_id g
    (fun i => (l.val:ℝ) • L i) (mul_nonneg (Nat.cast_nonneg _) k) (by
      intro i
      rw [scaleCost,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (u i) (by positivity))
  have w₀ := shell_cost _ corners_inj g (fun i => τ⁻¹ • N i) (mul_nonneg (inv_pos.mpr ht).le z)
    (by
      intro i
      rw [scaleCost,abs_of_pos (inv_pos.mpr ht)]
      exact mul_le_mul_of_nonneg_left (v i) (by positivity))
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (h i) (w₀ i)

include d p e in
theorem wilson_density (l : ℕ+) (M : Shape) :
    ∃ L : Densities l M,
      (∀ i, cost (w (marks l M) hr {scaledSite l i.1}) (L i) ≤ facePrice r ρ) ∧
      ∀ β : ℝ, 0 < β → incoming β b (fun U => β * Torus.energy U) L := by
  obtain ⟨L,c,q⟩ := face_rows (l := l) (M := M) hr d p e
  refine ⟨L,c,?_⟩
  intro β h v hv
  rw [normalizedAction,mul_div_cancel_left₀ _ h.ne',Torus.energy,Fintype.sum_prod_type]
  simp only [q v hv,Complex.ofReal_sum,defect]


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
