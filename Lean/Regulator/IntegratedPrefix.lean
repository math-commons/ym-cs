import RegulatorSequence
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
variable {K₀ d : ℝ} {H₀ : ℕ} (all : EveryWindow l s₁.r R J₀ δ ρ c d H₀)
    (linear : ∀ r ≤ N, ∀ j, ∀ h' : j ≤ r, r-j = H₀ →
      AnalyticHistory.Tested s₂.disk.data.pos c d (pieceMap S₀ j r h'))
    (params : ℕ → Parameters) (det : ∀ i, AnalyticHistory.Family (y (i+1)).grid)
    (ready : ∀ i < N, TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K + T₁) (params i))
    (cost : ∀ i < N, AnalyticHistory.fits s₂.disk.data.pos (det i) L₁)
    (cov : ∀ i < N, ∃ D, Invariant D (t/2) (det i))
    (x₀ : AnalyticHistory.Family (y 0).grid)

def target (l : ℕ+) (s : ℝ) (n : ℕ) (k d : ℝ) :=
  4 * exposure (cellCost s l) n * (k+(d+1))

def Constructed (s₁ s₂ : Scale l m₁ H₁) (τ R K t : ℝ) (k₁ : ℤ)
    (T₁ L₁ : ℝ) (N : ℕ) (y : ℕ → Level) (W₀ : ∀ i, Sub (y i) (y (i+1)))
    (μ₁ : Measure Colour.Triple) (params : ℕ → Parameters)
    (det : ∀ i, AnalyticHistory.Family (y (i+1)).grid)
    (x₀ : AnalyticHistory.Family (y 0).grid) :=
  ∃ g : ∀ i, Rule (y i) (y (i+1)),
    let x := AnalyticHistory.iterate (M := fun i => (y i).grid) W₀ g x₀
    (∀ i < N, Uses s₁ s₂ τ R K t k₁ T₁ μ₁ (params i) _ _ (W₀ i) (det i) (g i)) ∧
    (∀ n ≤ N, RealStored s₂.disk.data.pos (t/2) T₁ (x n)) ∧
    ∀ i < N, Accounts s₂.disk.data.pos (t/2) L₁ (W₀ i) (x i) (g i (x i)) (x (i+1))

include ht p₀ hl eq links all linear ready cost cov in
theorem integrated
    (kx : 0 ≤ K₀) (kd : 0 ≤ L₁)
    (kn : T₁ = target l s₂.r H₀ K₀ L₁)
    (initial : AnalyticHistory.fits s₂.disk.data.pos x₀ K₀)
    (z0 : ∀ v, Scalar.value (x₀ v) 0 = 0)
    (inv : ∃ D, Invariant D (t/2) x₀) :
    Constructed s₁ s₂ τ R K t k₁ T₁ L₁ N y W₀ μ₁ params det x₀ := by
  subst T₁
  rw [← eq] at all
  have u := all _ _ kx kd
  have n : 0 ≤ target l s₂.r H₀ K₀ L₁ := by
    unfold target
    have j := exposure_one u.propagation H₀
    have f := zero_le_one.trans j
    positivity
  obtain ⟨g,p⟩ := updates h μ₁ hl ht p₀ links params det ready cost cov n
  refine ⟨g,fun i hi => (p i hi).2,?_⟩
  exact local_windows (M := fun i => (y i).grid) S₀ W₀ g x₀ (fixed_rate h eq links)
    u linear (half_pos p₀).ne' initial z0 inv (fun i hi => (p i hi).1)

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
