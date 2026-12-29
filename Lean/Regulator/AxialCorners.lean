import AxialRoute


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
namespace Axial

open Schur.Window
variable (x y : Site M) (i j k : Axis) (a t : ℝ)

include hr in
lemma average_price (e : Extension B r D) :
    mass l r (start l y) (meanError B y i k) ≤ 6*Real.exp (r*7)*(D*faceStart r) := by
  rw [meanError,times _ _ (by positivity)]
  have q := bend hr B e k
  refine (mul_le_mul_of_nonneg_left (mass_sum _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ =>
    stapled hr (start l y) i (fieldAt B k) q v)) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀
    (by exact_mod_cast Fintype.card_ne_zero),YMCS.Ward.Path.ratio]
  field_simp

include hr in
lemma straight_lift (e : Extension B r D)
    (u : ∀ x j k, mass l r (start l x) (predictionAt B x j k) ≤ c) :
    Straight B r (c+6*Real.exp (r*7)*(D*faceStart r)) := by
  intro x j k
  rw [← add_sub_cancel_right (part _ _ _ _) (meanError B x j k),← mean_jet]
  exact (mass_minus _ _ _ _ _).trans (add_le_add (u x j k) (average_price hr B x j k e))

lemma small_rate (x : Site (fine l M)) (v : Row M) (p : r ≤ α) :
    mass l r x v ≤ mass l α x v :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right p dist_nonneg)) (abs_nonneg _)

lemma charge_mono (g : r ≤ α) (p : 0 ≤ D) (a : 0 ≤ c) (n : ℕ) :
    0 ≤ costAt 1 r c (D*faceStart r) n ∧
    costAt 1 r c (D*faceStart r) n ≤ costAt 1 α c (D*faceStart α) n := by
  induction n with
  | zero => exact ⟨a,le_rfl⟩
  | succ n ih =>
    obtain ⟨q,v⟩ := ih
    rw [costAt,costAt,price,price,extra,extra]
    constructor
    · have : 0 ≤ faceStart r := by unfold faceStart; positivity
      positivity
    unfold faceStart
    gcongr
    exact v

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
