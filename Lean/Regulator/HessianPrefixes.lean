import HessianSequence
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
variable {v w : Level} {S W : Sub v w} {P₁ : Parameters}
  {T₁ L₁ : ℝ} {k₁ : ℤ} (μ₁ : Measure Colour.Triple) [μ₁.IsAddHaarMeasure]
  (hl : 2 ≤ l.val) (ht : 0 < τ) (p₀ : 0 < t)
  (eq : s₂.r = s₁.r)
  (coup : Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W)
variable (ds : Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ q) (hi : q < 1)
  (rate : s₂.r ≤ r)

def Rest (s₁ s₂ : Scale l m₁ H₁) (τ R K t : ℝ) (k₁ : ℤ)
    (T₁ L₁ K₀ c d : ℝ) (H₀ N : ℕ) (y : ℕ → Level)
    (S W : ∀ i, Sub (y i) (y (i+1))) (D J : ℝ)
    (F : ∀ i, AnalyticHistory.Family (y (i+1)).grid) :=
  (∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = H₀ →
    AnalyticHistory.Tested s₂.disk.data.pos c d (pieceMap S j r h')) →
  ∀ μ₁ : Measure Colour.Triple, ∀ [μ₁.IsAddHaarMeasure],
  ∀ det : ∀ i, AnalyticHistory.Family (y (i+1)).grid,
    (∀ i < N, AnalyticHistory.fits s₂.disk.data.pos (det i) L₁) →
    (∀ i < N, ∃ D, Invariant D (t/2) (det i)) →
  ∀ x₀ : AnalyticHistory.Family (y 0).grid,
    AnalyticHistory.fits s₂.disk.data.pos x₀ K₀ →
    (∀ v, Scalar.value (x₀ v) 0 = 0) → (∃ D, Invariant D (t/2) x₀) →
  ∀ cut, Cut D N y cut → ∃ params,
    Schedule s₂ (fixedCost s₁ k₁ R K + T₁) D N y cut params ∧
    Constructed s₁ s₂ τ R K t k₁ T₁ (J+L₁) N y W μ₁ params (F+det) x₀

def HessianPrefixes (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q c d : ℝ) (H₀ : ℕ) :=
  ∀ k : ℤ, ∀ K₀ L₁, 0 ≤ K₀ → 0 ≤ L₁ →
    let T₁ := target l s₂.r H₀ K₀ (hessianCost l r q + L₁)
    ∃ ε d₁, 0 < ε ∧ 0 < d₁ ∧
    ∀ (N : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (y : ℕ → Level) (S W : ∀ i, Sub (y i) (y (i+1))),
      (y N).grid = M ∧ (y N).coupling = β ∧
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y ∧
      (∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
        (y i) (y (i+1)) (S i) (W i)) ∧
      Cut d₁ N y (fun _ => d₁) ∧
      ∃ F, (∀ i < N, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q _ _ (W i) (F i)) ∧
        Rest s₁ s₂ τ R K t k T₁ L₁ K₀ c d H₀ N y S W d₁ (hessianCost l r q) F

include ht ds ang lo hi rate in
theorem localize {d : ℝ} {H₀ : ℕ}
    (e : EveryPrefix s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q c d H₀) :
    HessianPrefixes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q c d H₀ := by
  intro k K₀ L₁ k₀ j T₁
  obtain ⟨ε,u,p,g,f⟩ := e k K₀ _ k₀ (add_nonneg (price_pos h lo hi l) j)
  refine ⟨ε,u,p,g,?_⟩
  intro N M β b q
  obtain ⟨y,S,W,m,c,pre,links,a,pay⟩ := f N M β b q
  obtain ⟨F,z⟩ := sequence_hessian h ht ds ang lo rate links
  refine ⟨y,S,W,m,c,pre,links,a,F,z,?_⟩
  intro test μ inst det cost cov x₀ initial zero inv cut eligible
  have w (i) (hi : i < N) := Origin.data h (z i hi)
  exact pay test μ (F+det) (fun i hi => fits_plus (w i hi).1 (cost i hi))
    (fun i hi => sum_eligible (w i hi).2 (cov i hi)) x₀ initial zero inv cut eligible
end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
