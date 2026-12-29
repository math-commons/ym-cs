import CompleteStationary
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
variable {F : AnalyticHistory.Family w.grid}
    (origin : Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w W F)
    {y : ℕ → Level}
    {S₀ W₀ : ∀ i, Sub (y i) (y (i+1))}
    (links : ∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (y i) (y (i+1)) (S₀ i) (W₀ i))
open Retained
variable (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R E t)
  (grid : Grid l s₁.disk.data.pos t k₁ L₁)

theorem WilsonRatioAt.data (a : WilsonRatioAt l τ h t k₁ L₁ v w F) :
    Eligible h t L₁ F := by
  cases a with
  | ratio _ _ p _ => exact p

def CanonicalPrefixes (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (τ : ℝ) (h : 0 < r) (D K R D₀ δ J₀ ρ t m Λ D₁ E q c d : ℝ) (H₀ : ℕ) :=
  ∀ k : ℤ, ∀ C₁, 0 ≤ C₁ → Grid l s₁.disk.data.pos t k C₁ →
    let L₁ := localCost s₁ k + C₁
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
          ((∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = H₀ →
            AnalyticHistory.Tested s₂.disk.data.pos c d (pieceMap S j r h')) →
          ∀ μ : Measure Colour.Triple, ∀ [μ.IsAddHaarMeasure], ∀ cut, Cut d₁ N y cut →
          ∃ params, Schedule s₂ (fixedCost s₁ k R K + T₁) d₁ N y cut params ∧
            Constructed s₁ s₂ τ R K t k T₁ (hessianCost l r q + L₁) N y W μ params (F+Y) 0)

include ht ds ang dr budget eq in
theorem canonical {d : ℝ} {H₀ : ℕ}
    (u : HessianPrefixes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q c d H₀) :
    CanonicalPrefixes s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q c d H₀ := by
  intro k C₁ a grid L₁ T₁
  have e := WilsonFree.size_nn s₁.disk
  have b : 0 ≤ L₁ := by unfold L₁ localCost; positivity
  obtain ⟨ε,d₁,h₁,y,p⟩ := u k 0 L₁ le_rfl b
  refine ⟨ε,d₁,h₁,y,?_⟩
  intro N M β p₁ low
  obtain ⟨v,S,W,i,j,past,links,f,F,o,add⟩ := p N M β p₁ low
  obtain ⟨Y,ratio⟩ := stationary_all h ht eq ds ang dr budget grid past o
  refine ⟨v,S,W,i,j,past,links,f,F,o,Y,ratio,?_⟩
  intro test μ inst cut g
  obtain ⟨⟨cost,d⟩,z⟩ := null_family (t := t) s₂.disk.data.pos (v 0).grid
  have good (i) (hi : i < N) := WilsonRatioAt.data s₂.disk.data.pos (ratio i hi)
  exact add test μ Y (fun i hi => (good i hi).1) (fun i hi => (good i hi).2) 0 cost z d cut g

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
