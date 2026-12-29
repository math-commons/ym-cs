import EnvelopeResponse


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

variable {γ J : ℝ} (pg : 0 < γ) (b₁ : 0 < J)
def estimate (γ J : ℝ) := 3*(J * RootCount.price 3 (γ/2) 0)

lemma separation (l : ℕ+) : dist (scaledSite l (start l x)) (scaledSite l (start l y)) =
    dist (locate x) (locate y) := by
  rw [scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div]
  have e := (YMCS.Ward.Path.isometry l M).dist_eq (locate x) (locate y)
  rw [YMCS.Ward.Path.corner,YMCS.Ward.Path.corner,
     YMCS.Ward.Path.scaled (ratio_pos _).le] at e
  exact e

include pg b₁ in
lemma action_price (l : ℕ+) (C₁ : Schur.Cov M) (z : VacuumDensity.Bound C₁ γ J) (u : r ≤ γ/2) :
    mass l r (start l x) (actionRow C₁ x i k) ≤ estimate γ J := by
  have w (f : Site M × Axis) (j : Axis) :
      Real.exp (r * dist (locate x) (locate f.1)) * |actionRow C₁ x i k (f,j)| ≤
      J * Real.exp (-(γ/2)*dist (locate x) (locate f.1)) := by
    have g : |actionRow C₁ x i k (f,j)| ≤ J * Real.exp (-γ*dist (locate x) (locate f.1)) := by
      simp only [actionRow]
      split
      · rw [dist_comm]
        exact (Complex.abs_re_le_norm _).trans (z _ _ _ _)
      rw [abs_zero]
      positivity
    refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,← add_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)) b₁.le
  rw [mass,Fintype.sum_prod_type,sum_comm]
  simp only [rawMark,Slice.corner,separation]
  have t (j : Axis) :
      (∑ f : Site M × Axis, Real.exp (r * dist (locate x) (locate f.1)) *
        |actionRow C₁ x i k (f,j)|) ≤ J * RootCount.price 3 (γ/2) 0 := by
    refine (sum_le_sum (fun f _ => w f j)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (VacuumDensity.count pg x) b₁.le
  simpa only [estimate,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using sum_le_sum (s := univ) (fun j _ => t j)

theorem uniform_prediction (ht : 0 < τ) :
    ∃ γ D, 0 < γ ∧ 0 ≤ D ∧
    ∀ {l : ℕ+} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    2 ≤ l.val → Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∀ x i k, mass l γ (start l x) (predictionAt B x i k) ≤ D := by
  obtain ⟨γ,J,p,t,z⟩ := spatial_kernel ht
  refine ⟨γ/2,1+τ*estimate γ J,by positivity,?_,?_⟩
  · have b : 0 < 1 - Real.exp (-(γ/2)/3) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    unfold estimate RootCount.price
    positivity
  intro l M β C A hl old B x i k
  rw [read_row B old x i k ht]
  refine (mass_minus _ _ _ _ _).trans ?_
  rw [entry,times _ _ ht.le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (action_price x i k p t l _ (z (.advance (data old).1 hl)) le_rfl) ht.le)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
