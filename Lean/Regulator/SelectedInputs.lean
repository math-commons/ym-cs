import SelectedChart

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

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

open Smoothing.MatrixData
namespace Criterion

open VacuumDensity Inputs


variable {L₀ μ J₁ K₁ : ℝ}

def Selected (l : ℕ+) (τ : ℝ) (h : 0 < r) (D R D₀ δ b a L₀ : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∃ L, TrialFor L B h D R D₀ δ b ∧ Matches L a L₀

lemma face_cut (p : r ≤ μ) (f : FaceTest l τ μ L₀) : FaceTest l τ r L₀ := by
  intro n M β C A u B i
  obtain ⟨v,e,y⟩ := f u B i
  exact ⟨v,e,(carry_rate _ _ _ p).trans y⟩

lemma select_inputs (ht : 0 < τ) (hl : 2 ≤ l.val) (hb : 0 < b)
    (i : 0 < η) (j : η ≤ 1) (g : 0 < δ) (d : δ ≤ 1)
    (w : loss l r δ ≤ 1/4) (p : 0 ≤ K₁) (low : a ≤ r) (nc : 0 ≤ c)
    (u : 8*c+4*η ≤ δ/2) (link : c ≤ L₀*YMCS.Ward.Path.ratio l)
    (sm : Smooth l τ (r+r) c) (fc : FaceTest l τ (r+r) L₀)
    (rot : Smoothing.Prepares (Smoothing.MatrixData.budget l (r+r) c η) b)
    (f : TrialInput.Supplied l τ h.le J₁ b) (v : Jets l τ h.le K₁ b) :
    Selected l τ h D (Inputs.price l r K₁ J₁) (multiplier l r η D) δ b a L₀ := by
  intro n M β C A z B
  obtain ⟨Y,S,p₁⟩ := sm z B
  have t := linear h.le B Y S p₁ nc i.le u
  refine ⟨smoothed S η,Inputs.select_trial B h _ ht hl hb i j g d w p
    (Inputs.solved z) f (v z) (rot _ _ _ _ _ B _ _ _ _ _ _ _ t),?_⟩
  intro T x y
  exact Smoothing.MatrixData.one_step B Y S p₁ η T (by linarith) x y link (fc z B)
end Criterion
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
