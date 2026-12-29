import AxialRaw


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

def constPrice (r c D : ℝ) := costAt 1 r c (D * faceStart r) 3

lemma rescale (l : ℕ+) (r c D : ℝ) (n : ℕ) :
    costAt l r ((l.val:ℝ)⁻¹*c) (D * YMCS.Ward.Path.ratio l * YMCS.Ward.Path.ratio l * faceStart r) n =
      (l.val:ℝ)⁻¹ * costAt 1 r c (D*faceStart r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [costAt,costAt,price,price,ih,extra,extra,YMCS.Ward.Path.ratio]
    norm_num
    field_simp

lemma pos_factor (r : ℝ) (p : 0 ≤ c) (q : 0 ≤ D) : 0 ≤ constPrice r c D := by
  unfold constPrice
  simp only [costAt,price,extra,faceStart]
  positivity

lemma norm_bound (l : ℕ+) (r c D : ℝ) :
    rawPrice l r c D = constPrice r c D / l.val := by
  rw [rawPrice,constPrice,rescale,div_eq_inv_mul]

def StraightAt (l : ℕ+) (τ r c : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A, Straight B r c

include hr in
theorem smooth (e : FaceTest l τ r D) (g : StraightAt l τ r c) :
    Smooth l τ r (constPrice r c D / l.val) := by
  intro n M β C A v B
  rw [← norm_bound]
  exact representative hr B (e v B) (g v B)

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
