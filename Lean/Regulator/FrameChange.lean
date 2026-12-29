import RawShiftPrice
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

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


namespace Frame
open YMCS.Torus.WilsonFree (Six chooseSide)

open Conversion
variable (A₀ : Chart) (X Z : Motion l M) {s₀ d ε : ℝ} (hs : 0 ≤ s₀)
  (f : Rows (markAt l M) (mix l M) hs d X)
  (g : Rows (markAt l M) (mix l M) hs ε Z)
  (sm : d ≤ A₀.radius/2) (ti : ε ≤ A₀.radius/2) (po : 0 ≤ ε)
  (a : Free l M)

variable (ht : 0 < t) (he : 0 < η) (room : A₀.radius⁻¹*ε ≤ η*t/2)

def change (η t : ℝ) : Changes l M :=
  Sum.elim ((4*η*t)⁻¹ • step A₀ X Z) 0

include f g sm ti po ht he room in
lemma change_cost :
    Rows (Conversion.expand ∘ marks l M) (mix l M) hs (1/8) (change A₀ X Z η t) := by
  rintro (i|i)
  · rw [change,Sum.elim_inl,Pi.smul_apply,scaleCost,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (price A₀ X Z hs f g sm ti po i)
      (by positivity : 0 ≤ (4*η*t)⁻¹)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [change,Sum.elim_inr,Pi.zero_apply,zeroCost]
  norm_num

include f g sm ti in
lemma change_zero (v : InputValue M)
    (zero : ∀ j, evaluate (Conversion.atZero v l) (Z j) = 0) :
    ∀ j, evaluate (Conversion.atZero v l) (change A₀ X Z η t j) = 0 := by
  rintro (j|j)
  · rw [change,Sum.elim_inl,Pi.smul_apply,map_smul,vanishes j A₀ X Z hs f g sm ti v zero,smul_zero]
  exact map_zero _

end Frame
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
