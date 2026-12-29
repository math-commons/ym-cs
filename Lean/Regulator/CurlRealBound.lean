import CurlPairBound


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


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)
variable (o₁ : Schur.Orbit τ (fine l M) β C) (hl : 2 ≤ l.val) (ht : 0 < τ)

lemma transport_sum :
    ∑ p ∈ Cells.fiber l q, Aliases.W (label l M p)^2 ≤ 27 := by
  have e := Aliases.derivatives ((Cells.fiber l q).image (label l M)) 1 (by decide)
  rw [sum_image (distinct _ _)] at e
  simpa only [pow_one,div_self (Aliases.length_pos _).ne',one_mul] using e

include o₁ ht hl in
lemma block_cost :
    ‖blockWeight l τ C p i j a b‖ ≤ 2*constant τ * Aliases.W (label l M p)^2 := by
  have h := constant_pos ht
  rw [blockWeight,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split
    · exact leg_cost i j a p o₁ hl ht
    rw [norm_zero]
    positivity
  split
  · exact leg_cost j i a p o₁ hl ht
  rw [norm_zero]
  positivity

include o₁ ht hl in
theorem real_bound :
    ‖realFaces l τ C x i j a b q‖ ≤ 54 * constant τ := by
  have h := constant_pos ht
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun p => 2*constant τ * Aliases.W (label l M p)^2)
    (fun p _ => ?_)).trans ?_)
  · rw [norm_mul,p.norm_apply,one_mul]
    exact block_cost i j a b p o₁ hl ht
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (transport_sum (l := l) q)
    (by positivity : 0 ≤ 2*constant τ)).trans_eq (by ring)

theorem real_faces (ht : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {l : ℕ+} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)},
      2 ≤ l.val → Schur.Orbit τ (fine l M) β C →
      ∀ (x : Site (fine l M)) (i j : Axis), ∃ F : Axis → Axis → Mode M → ℂ,
      (∀ a, amplitude l τ C x i j a = outputAt F a) ∧ ∀ u v q, ‖F u v q‖ ≤ B := by
  have h := constant_pos ht
  refine ⟨54*constant τ,by positivity,?_⟩
  intro l M β C hl o x i j
  exact ⟨realFaces l τ C x i j,fun a => factorization x i j a C τ,
    fun u v q => real_bound x i j u v q o hl ht⟩

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
