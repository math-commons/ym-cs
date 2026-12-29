import ThreeEstimates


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

def modeRow (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M))
    (p : Mode (fine l M)) (i j a : Axis) :=
  wedge (Schur.k p) (fun u => (C p u:ℂ) * (conj (Cells.symbol l M p u) *
    mat (Schur.step l M τ C) (foldMode l M p) u a)) i j

lemma current_probe (C₁ : Schur.Cov M) (g : Schur.Positive C₁) (b : ℝ) (t : ℂ) (u : Axis) :
    Schur.current C₁ (Cells.normalized b (spike y a t)) q u =
      mat C₁ q u a * ((Schur.Window.scale b M:ℂ)*q (-y)*t) := by
  simp only [current_apply g,normalized_spike,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

lemma mode_formula (ht : 0 < τ) (g : Schur.History (fine l M) β C)
    (t : ℂ) (v : Angle (fine l M))
    (e : Schur.block β τ C (spike y a t) v =
      Schur.value (β/l.val) (Schur.step l M τ C) (spike y a t)) :
    Cells.normalized β (fun z _ => TreeQuotient.curl (d _) v z i j) p i =
      modeRow l τ C p i j a * ((Schur.Window.scale (β/l.val) M:ℂ)*foldMode l M p (-y)*t) := by
  let X : Schur.Stage (fine l M) := ⟨β,C,g,v⟩
  have f := Schur.Stage.one X (spike y a t) ht (u := v) e rfl
  rw [normalized_curl]
  change wedge (Schur.k p) (X.modes p) i j = _
  by_cases h : p = 0
  · subst p
    simp [modeRow,wedge,Schur.zero_k]
  have eq (u) : (C p u:ℂ) * (conj (Cells.symbol l M p u) *
      (Schur.Stage.advance l X (spike y a t) ht).forceAt (foldMode l M p) u) =
      X.modes p u - Schur.shift C X.modes p * Schur.k p u := by
    change (C p u:ℂ) * Schur.pull l (Schur.Stage.advance l X (spike y a t) ht).forceAt p u = _
    rw [← f,Schur.Stage.forceAt,Schur.current_eq (Schur.history g).2.1 X.modes h]
  have eq' (u) := eq u
  simp only [Schur.Stage.forceAt,Schur.Stage.advance,X,Schur.Stage.modes,
    current_probe y a _ _ (Schur.history (.advance g ht)).2.1] at eq'
  simp only [Schur.Stage.modes,X,modeRow,wedge]
  linear_combination (Schur.k p j) * eq' i - (Schur.k p i) * eq' j

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
