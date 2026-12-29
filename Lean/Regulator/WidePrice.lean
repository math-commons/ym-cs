import TwoRadii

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

structure Bounds (D : ℝ) (h : 0 < r) (R D₀ δ : ℝ) : Prop where
  positive : 1 ≤ R
  low : pays h.le R P.low
  starts : ∀ y, Starts 2 (P.low y)
  high : ∀ x, cost (w loc h.le {Slice.corner l M x}) (P.quad x) ≤ R
  homogeneous : ∀ x, degreePart 2 (P.quad x) = P.quad x
  rest : jointPays (add_nonneg h.le h.le) R P.rest
  cubic : ∀ x, Starts 3 (P.rest x)
  linear : accepts h.le (δ/2) L
  exact_linear : ∀ i, degreePart 1 (L i) = L i
  angles : accepts h.le R P.angled
  higher : ∀ i, Starts 2 (P.angled i)
  bound : 0 < δ ∧ δ ≤ 1 ∧ loss l r δ ≤ 1/4
  multiplier : factor l r P.coefficient D ≤ D₀

def shrink (P : Background l M) (σ : ℝ) : Background l M :=
  {P with
    low := fun y => energyAt σ (P.low y)
    angled := fun i => AnalyticHistory.residual σ (P.angled i)}

def enlarged (P : Background l M) (σ : ℝ) : Joint l M := fun y => boost σ (P.rest y)

include p u₀ in
theorem budget (g : Bounds P L D h R D₀ δ) (t : D₀*(64*σ*R) ≤ 1/8) :
    Budget (shrink P σ) (enlarged P σ) L D h R D₀ δ (64*σ*R) := by
  have m : σ ≤ 1 := by linarith
  have v : 4*σ ≤ 1 := by linarith
  have k : 0 ≤ R := by linarith [g.positive]
  refine ⟨g.positive,?_,g.high,fun i => exact_degree (g.homogeneous i),?_,?_,g.linear,?_,
    g.bound,g.multiplier,by positivity,mul_le_of_le_one_left k u₀,t⟩
  · intro y
    have f := price_at p m (w (fineMark M) h.le {locate y}) (P.low y) 0
    rw [starts_iff.mp (g.starts y),pow_zero,one_mul] at f
    exact f.trans (g.low y)
  · intro y
    have f := price_at (by positivity : 0 < 4*σ) v (w (marks l M) (add_nonneg h.le h.le)
      {Slice.corner l M y}) (P.rest y) 1
    rw [starts_iff.mp (g.cubic y),pow_one] at f
    rw [enlarged,boost,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<16)]
    exact (mul_le_mul_of_nonneg_left (f.trans
      (mul_le_mul_of_nonneg_left (g.rest y) (by positivity))) (by norm_num : (0:ℝ) ≤ 16)).trans_eq
        (by ring)
  · exact fun i => (((g.cubic i).radial (by positivity : 0 ≤ 4*σ) v).times _).times _
  exact fun i => (residual_bound p m _ _ (g.angles i)).trans (mul_le_of_le_one_left k m)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
