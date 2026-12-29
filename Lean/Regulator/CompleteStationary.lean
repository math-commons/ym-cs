import SignedGrid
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

inductive WilsonRatioAt (l : ℕ+) (τ : ℝ) (h : 0 < r) (t : ℝ) (k : ℤ) (J : ℝ) :
    (v w : Level) → AnalyticHistory.Family w.grid → Prop where
  | ratio {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {Y : Dens M} (B : Branch l M β τ A)
      (X : AnalyticHistory.Family M) (a : Eligible h t J X) (f : Desired B t k X) :
      WilsonRatioAt l τ h t k J ⟨fine l M,β,C,A,G⟩
        ⟨M,β/l.val,Schur.step l M τ C,B.output,Y⟩ X

include ht ds ang dr budget grid origin eq in
theorem Origin.wilson {n : ℕ}
    (p : Level.reached l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t n v) :
    ∃ X, WilsonRatioAt l τ s₂.disk.data.pos t k₁ (localCost s₁ k₁ + L₁) v w X := by
  cases origin with
  | @hessian M β C A G Y B step H u N V η W L F ce pos feed y =>
    obtain ⟨old,_⟩ := Route.ends _ _ p
    obtain ⟨X,a,e⟩ := Retained.stationary B h u old k₁ s₁ ds ang ht dr budget ce.point ce.price
    obtain ⟨Z,b,f⟩ := Retained.join B s₁.disk.data.pos k₁ X a e grid
    exact ⟨_,.ratio B Z ⟨slower_price s₁.disk.data.pos Z b.1 _ eq.le,b.2⟩ f⟩

variable (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ J₀ ρ t N y)
    {F₁ : ∀ i, AnalyticHistory.Family (y (i+1)).grid}
    (origins : ∀ i < N, Origin s₁ s₂ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q
      (y i) (y (i+1)) (W₀ i) (F₁ i))

include ht ds ang dr budget grid past origins eq in
theorem stationary_all :
    ∃ X : ∀ i, AnalyticHistory.Family (y (i+1)).grid,
      ∀ i < N, WilsonRatioAt l τ s₂.disk.data.pos t k₁ (localCost s₁ k₁ + L₁)
        (y i) (y (i+1)) (X i) := by
  have p (i : ℕ) : ∃ X : AnalyticHistory.Family (y (i+1)).grid, i < N →
      WilsonRatioAt l τ s₂.disk.data.pos t k₁ (localCost s₁ k₁ + L₁)
      (y i) (y (i+1)) X := by
    by_cases u : i < N
    · obtain ⟨X,d⟩ := Origin.wilson h ht eq ds ang (origins i u) dr budget grid (past.2.1 i u.le)
      exact ⟨X,fun _ => d⟩
    · exact ⟨0,fun a => (u a).elim⟩
  choose X w using p
  exact ⟨X,w⟩
end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
