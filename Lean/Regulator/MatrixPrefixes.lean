import RegulatorDisk
import IntervalWindow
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

def MatrixPrefixes (C₁ : ℝ) (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ : ℝ) (H₀ : ℕ) :=
  ∀ k : ℤ,
    let L₁ := localCost s₁ k + k.natAbs*C₁
    let T₁ := target l s₂.r H₀ 0 (hessianCost l r q + L₁)
    ∃ ε d₁, 0 < ε ∧ 0 < d₁ ∧
    ∀ (N : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (y : ℕ → Level) (S W : ∀ i, Sub (y i) (y (i+1))),
      (y N).grid = M ∧ (y N).coupling = β ∧
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y ∧
      (∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i)) ∧
      Cut d₁ N y (fun _ => d₁) ∧
      ∃ F, (∀ i < N, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q _ _ (W i) (F i)) ∧
        ∃ Y, (∀ i < N, WilsonRatioAt l τ s₂.disk.data.pos t k L₁ (y i) (y (i+1)) (Y i)) ∧
          ((∀ i < N, Powers.Local l s₁.r L₀ (S i)) →
          ∀ μ : Measure Colour.Triple, ∀ [μ.IsAddHaarMeasure], ∀ cut, Cut d₁ N y cut →
          ∃ params, Schedule s₂ (fixedCost s₁ k R K + T₁) d₁ N y cut params ∧
            Constructed s₁ s₂ τ R K t k T₁ (hessianCost l r q + L₁) N y W μ params (F+Y) 0)

theorem use_matrices {L₀ C₁ : ℝ} {H₀ : ℕ} (room : Powers.Room l L₀)
    (nn : 0 ≤ C₁) (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁))
    (a : CanonicalPrefixes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (Powers.input s₁.r L₀ H₀) (Powers.rate l H₀) H₀) (eq : s₂.r = s₁.r) :
    MatrixPrefixes C₁ s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ H₀ := by
  intro k
  obtain ⟨ε,v,p,u,o⟩ := a k _ (mul_nonneg (Nat.cast_nonneg _) nn) (grid k)
  refine ⟨ε,v,p,u,?_⟩
  intro N M β b x
  obtain ⟨y,S,W,f₁,f₂,i,j,z,F,hf,Y,hy,go⟩ := o N M β b x
  refine ⟨y,S,W,f₁,f₂,i,j,z,F,hf,Y,hy,?_⟩
  intro steps
  apply go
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
