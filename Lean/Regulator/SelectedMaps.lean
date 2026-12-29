import SelectedChain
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

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
open Smoothing.MatrixData Criterion VacuumDensity Inputs

open Retained


variable {L₀ : ℝ}

theorem select_maps {y : ℕ → Level} (room : Powers.Room l L₀) (eq : s₂.r = s₁.r)
    (v : ∀ i < N, EdgeOK s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ (y i) (y (i+1))) :
    ∃ S W : ∀ i, Sub (y i) (y (i+1)),
      (∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i)) ∧
      (∀ i < N, Powers.Local l s₁.r L₀ (S i)) ∧
      ∀ H : ℕ, ∀ x ≤ N, ∀ n, ∀ a : n ≤ x, x-n = H →
        AnalyticHistory.Tested s₂.disk.data.pos (Powers.input s₁.r L₀ H) (Powers.rate l H)
          (pieceMap S n x a) := by
  have r (i : ℕ) : ∃ S W, i < N → Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (y i) (y (i+1)) S W ∧ Powers.Local l s₁.r L₀ S := by
    by_cases p : i < N
    · obtain ⟨S,W,f⟩ := v i p
      exact ⟨S,W,fun _ => f⟩
    · let Z : Sub (y i) (y (i+1)) := ⟨0,0,by simp⟩
      exact ⟨Z,Z,fun h => (p h).elim⟩
  choose S W f using r
  have steps := fun i hi => (f i hi).2
  refine ⟨S,W,fun i hi => (f i hi).1,steps,?_⟩
  intro H₀
  have e := Powers.local_tests (G := fun i => (y i).grid) s₁.disk.data.pos room S steps H₀
  intro x hx n a b
  have c := e x hx n a b
  exact (show ∀ {r₀ : ℝ} (p : 0 < r₀), r₀ = s₁.r →
    AnalyticHistory.Tested p (Powers.input s₁.r L₀ H₀) (Powers.rate l H₀) (pieceMap S n x a)
      from fun p w => by subst_vars; exact c) s₂.disk.data.pos eq


end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
