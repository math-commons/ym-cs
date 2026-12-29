import BranchStages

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

namespace Inputs
variable {K₁ : ℝ}

def Jets (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (K₁ b : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Stage l τ n (fine l M) β C A → JetPrice hr K₁ b β A

def Turns (l : ℕ+) (τ : ℝ) (hr : 0 ≤ r) (η δ b : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A, Turn B hr η δ b

theorem combine_stages {J₁ : ℝ} (ht : 0 < τ) (hl : 2 ≤ l.val) (hb : 0 < b)
    (i : 0 < η) (j : η ≤ 1) (g : 0 < δ) (d : δ ≤ 1) (w : loss l r δ ≤ 1/4) (p : 0 ≤ K₁)
    (f : TrialInput.Supplied l τ h.le J₁ b)
    (v : Jets l τ h.le K₁ b) (q : Turns l τ h.le η δ b) :
    Steps l τ h D (price l r K₁ J₁) (multiplier l r η D) δ b := by
  intro n M β C A u
  have old := solved u
  obtain ⟨B,x,_⟩ := next_solution old ht hl
  exact ⟨B,x,build_step B h ht hl hb i j g d w p old f (v u) (q u B)⟩

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
