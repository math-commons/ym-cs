import SelectedMaps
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
def ClosedPrefixes (C₁ : ℝ) (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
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
          (∀ i < N, Powers.Local l s₁.r L₀ (S i)) ∧
          ∀ μ : Measure Colour.Triple, ∀ [μ.IsAddHaarMeasure], ∀ cut, Cut d₁ N y cut →
          ∃ params, Schedule s₂ (fixedCost s₁ k R K + T₁) d₁ N y cut params ∧
            Constructed s₁ s₂ τ R K t k T₁ (hessianCost l r q + L₁) N y W μ params (F+Y) 0


theorem closed_prefix {C₁ : ℝ} {H₀ : ℕ} (hl : 2 ≤ l.val) (ht : 0 < τ) (p₀ : 0 < t)
    (eq : s₂.r = s₁.r) (ds : Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ q) (hi : q < 1)
    (rate : s₂.r ≤ r) (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R E t)
    (room : Powers.Room l L₀) (nn : 0 ≤ C₁)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁))
    (all : EveryWindow l s₁.r R J₀ δ ρ (Powers.input s₁.r L₀ H₀) (Powers.rate l H₀) H₀)
    (run : Guided s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀) :
    ClosedPrefixes C₁ s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q L₀ H₀ := by
  intro k L₁ T₁
  have e := WilsonFree.size_nn s₁.disk
  have b : 0 ≤ L₁ := by unfold L₁ localCost; positivity
  have a := add_nonneg (price_pos h lo hi l) b
  have tune : TuningAt s₂ (fixedCost s₁ k R K+T₁) := TwoFields.Coarse.prepare s₂ _
  obtain ⟨u,ε,j,f,p⟩ := tune
  refine ⟨min ε u,u,lt_min f j,j,?_⟩
  intro N M β q₁ v
  obtain ⟨C,A,G,y,r₀,e₁,edges⟩ := run N M β q₁
  obtain ⟨S,W,z,loc,test⟩ := select_maps h room eq edges
  obtain ⟨cut,pay⟩ := physical_prefix h hl ht p₀ eq r₀ z all p
    (by rw [e₁]; exact q₁) (by rw [e₁]; exact v) (le_refl 0) a rfl
  obtain ⟨F,o⟩ := sequence_hessian h ht ds ang lo rate z
  obtain ⟨Y,ratio⟩ := stationary_all h ht eq ds ang dr budget (grid k) r₀ o
  refine ⟨y,S,W,by rw [e₁],by rw [e₁],r₀,z,cut,F,o,Y,ratio,loc,?_⟩
  intro μ inst c g
  obtain ⟨⟨cost,d⟩,z₁⟩ := null_family (t := t) s₂.disk.data.pos (y 0).grid
  have good (i) (hi : i < N) := WilsonRatioAt.data s₂.disk.data.pos (ratio i hi)
  have w (i) (hi : i < N) := Origin.data h (o i hi)
  exact pay (test _) μ (F+Y) (fun i hi => fits_plus (w i hi).1 (good i hi).1)
    (fun i hi => sum_eligible (w i hi).2 (good i hi).2) 0 cost z₁ d c g

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
