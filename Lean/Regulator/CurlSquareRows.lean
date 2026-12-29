import CurlSquares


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
variable (F : Axis → Axis → Mode M → ℂ) (o : Site M)
variable {s₀ B₀ : ℝ} (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀)

lemma cost_square (w : ∀ i j q, ‖F i j q‖ ≤ B₀) :
    ∑ v, (symbolRow F o k v)^2 ≤ 9*B₀^2 := by
  rw [reindex]
  have t (z : ℝ) : ∑ b : Axis, (if b = k then z else 0)^2 = z^2 := by
    simp [ite_pow]
  simp only [symbolRow,feet,AnalyticHistory.tail,t]
  refine (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => single_square o (F i j) (w i j)))).trans_eq ?_
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def SquareRows (l : ℕ+) (τ D : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
  Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A,
  ∀ f : Face (fine l M), ∃ a : Face M → ℝ,
    diff (unrotated B) f = ∑ v, a v • incidence v ∧
    ∑ v, (a v)^2 ≤ (D / (l.val:ℝ)^2)^2

theorem uniform_square_rows (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ+, 2 ≤ l.val → SquareRows l τ D := by
  obtain ⟨D,h,w⟩ := real_faces ht
  refine ⟨3*D,by positivity,?_⟩
  rintro l hl n M β C A v B ⟨⟨⟨x,i⟩,k⟩,j⟩
  have old := Inputs.solved v
  obtain ⟨F,t,u⟩ := w hl (data old).1 x i j
  refine ⟨_,raw_division B old x i j k F ht t,?_⟩
  simp only [mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (cost_square k F (parent l M x) u)
    (sq_nonneg _)).trans_eq (by field_simp; ring)

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
