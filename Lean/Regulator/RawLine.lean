import TrialPolynomial
import FirstCommonDisk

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

variable {κ E₀ : ℝ}
namespace TrialInput

def feed (l : ℕ+) (M : Shape) (i : AngleSlot M) : Series (Letter l M) :=
  letter (.inr i) 1

def line (κ : ℝ) (i : Slot l M) := subst (responseLine B i.1 i.2 (2*κ)) (feed l M)

lemma feed_cost (i : AngleSlot M) :
    cost (w (marks l M) hr {rawMark l M i}) (feed l M i) ≤ 1 :=
  coarse_fit hr _ _

lemma line_cost (p : 0 ≤ κ) (v₀ : ∀ j, derivativeRow (response B) r j ≤ E₀) (i : Slot l M) :
    cost (w (marks l M) hr {loc i}) (line B κ i) ≤ 2*κ*E₀ := by
  have v := move (marks l M) hr (rawMark l M) hr {loc i} id (responseLine B i.1 i.2 (2*κ))
    (feed l M) (fun _ _ => le_rfl) (feed_cost hr)
  rw [Set.image_id] at v
  exact v.trans ((line_price B i.1 i.2 hr (by positivity)).trans
    (mul_le_mul_of_nonneg_left (v₀ i.1) (by positivity)))

lemma line_reading (hu : Box u) (hx : Box x) (κ : ℝ) (i : Slot l M) :
    evaluate (unitPoint (argument u x) (box_arg u x hu hx)) (line B κ i) =
      (κ • (response B (assemble M u) i.1 i.2):ℝ) := by
  have g : Box ((1/2:ℝ) • u) := Degrees.inside _ hu (by norm_num)
  have e (j : AngleSlot M) :
      evaluate (unitPoint (argument u x) (box_arg u x hu hx)) (feed l M j) =
      (((1/2:ℝ) • u) j : ℂ) := by rw [feed,letter_eval,mul_one]; rfl
  have b (j : AngleSlot M) := (boundNorm _ _).trans (feed_cost (l := l) (le_refl (0:ℝ)) j)
  rw [line,← eval_eq,apply_rows b _ g e,eval_eq _ _ g,line_read,map_smul,map_smul,map_smul,
    smul_smul,show (2*κ)*(1/2) = κ by ring]
  change κ • (↑(response B (assemble M u) i.1 i.2):ℂ) = _
  rw [Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]

lemma monotone {r α : ℝ} (p : r ≤ α) (j : Free l M) :
    derivativeRow (response B) r j ≤ derivativeRow (response B) α j := by
  unfold derivativeRow
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right p dist_nonneg)) (norm_nonneg _)

end TrialInput
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
