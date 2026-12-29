import UniformTransition
import UniformWindows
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

namespace Conversion
open Angular
variable (φ : Angular.R → Angular.R) (j : Axis)

variable {T : Fields M} {U : Fields (fine l M)} {d c D₀ : ℝ} {X : Displacement l M}
  {P : Background l M} {L : Lift l M}

variable {Z : Displacement l M} {G : Dens (fine l M)}
  (H : Form (bare l M τ (normalizedAction β A) 1 1))
  {J : ℝ} {s : ℝ} (hs : 0 < s)

variable {η : ℝ} (hl : 2 ≤ l.val) (le : s ≤ r) (w : δ ≤ 1/4)
  (z : Ready (3*R) D₀ K ρ) (a : ρ ≤ 1) (small : R*ρ ≤ δ/2)
  (q : 0 ≤ J) (e : J*ρ ≤ 1/4) (disk : Disk t J) (k : t ≤ ρ)

def EveryWindow (l : ℕ+) (s R J δ ρ c d : ℝ) (n : ℕ) :=
  ∀ K₀ L, 0 ≤ K₀ → 0 ≤ L →
    Window s (cellCost s l) (expense ρ R J δ) K₀ L
      (4 * exposure (cellCost s l) n * (K₀ + (L+1))) c d n

theorem choose_cost (l : ℕ+) (s : ℝ) (p : 1 ≤ R) (a : 0 ≤ J) (e : δ ≤ 1/4)
    (v : 0 ≤ c) {d : ℕ → ℝ} (y : Tendsto d atTop (𝓝 0)) :
    ∃ n, 0 < n ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ), EveryWindow l s R J δ ρ c (d n) n := by
  have h₁ : 0 < R := by linarith
  have h₂ : 0 < 1-δ := by linarith
  have h₃ : 0 ≤ cellCost s l := by unfold cellCost; positivity
  let B := (14*R+4*J)/(1-δ)/2
  have f : 0 ≤ B := by unfold B; positivity
  obtain ⟨n,b,hn,hb,g⟩ := choose_window s h₃ f v y
  refine ⟨n,hn,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with ρ j k
  have u := (g ρ j (le_of_lt k)).2.2
  rw [show 2*(ρ*B) = expense ρ R J δ by unfold B expense; ring] at u
  exact u

theorem simultaneous_small {b : ℝ} (hb : 0 < b) (j : 0 < δ)
    (v : ∀ᶠ t in 𝓝[>] (0:ℝ), Disk t J) (R : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ ∧ ρ ≤ b ∧ ρ ≤ 1 ∧ J*ρ ≤ 1/4 ∧ R*ρ ≤ δ/2 ∧
      ∀ t, 0 < t → t ≤ ρ → Disk t J := by
  obtain ⟨d,o,i⟩ := Metric.mem_nhdsWithin_iff.mp v
  have g (x u : ℝ) (p : 0 < u) : ∀ᶠ y in 𝓝[>] (0:ℝ), x*y < u :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (a := (0:ℝ))
      tendsto_id).const_mul x).eventually (gt_mem_nhds (by simpa using p))
  filter_upwards [self_mem_nhdsWithin,g 1 b hb,g 1 1 one_pos,g J (1/4) (by norm_num),
    g R (δ/2) (half_pos j),g 1 d o] with ρ y t z u m a
  refine ⟨y,by linarith,by linarith,u.le,m.le,?_⟩
  intro t f w
  exact i ⟨by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos f]; linarith,f⟩

end Conversion
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
