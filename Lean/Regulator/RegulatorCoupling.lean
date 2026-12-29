import IntegratedPrefix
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

def temperature (v : Level) := (Real.sqrt v.coupling)⁻¹

theorem Next.scale (b : Next l τ h ha D K R D₀ δ J₀ ρ t v w) :
    w.coupling = v.coupling / l.val := by
  cases b
  rfl

include past in
theorem past_coupling (i : ℕ) (u : i ≤ N) : (y i).coupling = (y N).coupling * l.val^(N-i) := by
  induction u using Nat.decreasingInduction with
  | self => simp
  | of_succ i u ih =>
    have w := Next.scale h _ (past.2.2 i u)
    rw [ih] at w
    rw [show N-i = N-(i+1)+1 by omega,pow_succ,← mul_assoc,w]
    exact (div_mul_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)).symm

include past in
theorem monotone_temperature (p : 0 < (y N).coupling) (i : ℕ) (u : i ≤ N) :
    0 < temperature (y i) ∧ temperature (y i) ≤ temperature (y N) := by
  have e : (y N).coupling ≤ (y i).coupling := by
    rw [past_coupling h past i u]
    exact le_mul_of_one_le_right p.le (one_le_pow₀ (by exact_mod_cast l.property))
  have f := p.trans_le e
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr f),(inv_le_inv₀ (Real.sqrt_pos.mpr f) (Real.sqrt_pos.mpr p)).mpr (Real.sqrt_le_sqrt e)⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
