import RegulatorCoupling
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
variable {y : ℕ → Level}
  {S₀ W₀ : ∀ i, Sub (y i) (y (i+1))}
  (live : UniformFeed s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q)
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y)
  (links : ∀ i < N, Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
    (y i) (y (i+1)) (S₀ i) (W₀ i))
variable {ε d₁ : ℝ}
  (εp : 0 < ε) (dp : 0 < d₁)
  (tune : ∀ {b δ : ℝ}, 0 < b → b ≤ ε → b ≤ δ → δ ≤ d₁ →
    ∃ P, TwoFields.Coarse.Ready s₂ T₁ P ∧ P.t = b ∧ P.δ = δ ∧ P.u = d₁)
  (p₁ : 0 < (y N).coupling) (low : temperature (y N) ≤ min ε d₁)

def Cut (d : ℝ) (N : ℕ) (y : ℕ → Level) (c : ℕ → ℝ) :=
  ∀ i < N, temperature (y (i+1)) ≤ c i ∧ c i ≤ d

def Schedule (s : Scale l m₁ H₁) (C d : ℝ) (N : ℕ) (y : ℕ → Level)
    (c : ℕ → ℝ) (params : ℕ → Parameters) :=
  ∀ i < N, TwoFields.Coarse.Ready s C (params i) ∧
    (params i).t = temperature (y (i+1)) ∧ (params i).δ = c i ∧ (params i).u = d

include past p₁ low in
theorem cut_exists : Cut d₁ N y (fun _ => d₁) := by
  intro i hi
  exact ⟨(monotone_temperature h past p₁ _ hi).2.trans (le_min_iff.mp low).2,le_rfl⟩

include past p₁ low tune in
theorem scheduled {c : ℕ → ℝ} (a : Cut d₁ N y c) :
    ∃ params, Schedule s₂ T₁ d₁ N y c params := by
  obtain ⟨u,v⟩ := le_min_iff.mp low
  have p : 0 < temperature (y N) := inv_pos.mpr (Real.sqrt_pos.mpr p₁)
  obtain ⟨P,_⟩ := tune p u v le_rfl
  have w (i : ℕ) : ∃ Q, i < N → TwoFields.Coarse.Ready s₂ T₁ Q ∧
      Q.t = temperature (y (i+1)) ∧ Q.δ = c i ∧ Q.u = d₁ := by
    by_cases j : i < N
    · obtain ⟨f,r⟩ := monotone_temperature h past p₁ (i+1) j
      obtain ⟨b,g⟩ := a i j
      obtain ⟨Q,o⟩ := tune f (r.trans u) b g
      exact ⟨Q,fun _ => o⟩
    · exact ⟨P,fun e => (j e).elim⟩
  choose params u using w
  exact ⟨params,u⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
