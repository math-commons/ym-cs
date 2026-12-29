import GaugePacket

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


namespace Smoothing

namespace MatrixData

variable (P₁ : Potential l M) (S : EdgeRows l M)
    (q : Representative B P₁ S r c)

variable (v : Row M) (i : Edge l M) (k : Axis)

def budget (l : ℕ+) (r c η : ℝ) :=
  1 + 8*(c+(treePrice l r c+Real.exp (r*(1/l.val)) * treePrice l r c)) + 4*η

lemma budget_pos (l : ℕ+) (r : ℝ) (p : 0 ≤ c) (j : 0 ≤ η) :
    0 < budget l r c η := by
  unfold budget treePrice
  positivity

include q hr in
theorem inputs_bound (p : 0 ≤ c) (j : 0 ≤ η) (k : Index) :
    cost (w (marks l M) hr {scaledSite l i.1}) (inputs P₁ S η i k) ≤ budget l r c η := by
  have y := gauge_bound hr B P₁ S q p i.1 k.2
  have t := next_bound hr B P₁ S q p i k.2
  have h : 0 ≤ treePrice l r c := by unfold treePrice; positivity
  have d : 0 ≤ Real.exp (r*(1/l.val)) * treePrice l r c := by positivity
  rw [inputs,budget]
  split_ifs
  · exact (code_cost hr _ _).trans (by linarith)
  · have a := (mass_minus l r i.1 (S i k.2)
      (P₁ i.1 k.2 - P₁ (step i.1 i.2) k.2)).trans
        (add_le_add (q.row i k.2) ((mass_minus _ _ _ _ _).trans (add_le_add y t)))
    exact (withHigh_cost hr _ i k.2 j).trans (by rw [original]; linarith)
  exact (code_cost hr _ _).trans (by linarith)

variable (q₂ : Representative B P₁ S (r+r) c)

include q₂ in
theorem linear (p : 0 ≤ c) (j : 0 ≤ η) (w : 8*c+4*η ≤ δ/2) :
    Linear B (gauge P₁) (inputs P₁ S η) (smoothed S η) hr (budget l (r+r) c η) η δ := by
  refine ⟨gauge_near P₁,fun i => inputs_bound (add_nonneg hr hr) B P₁ S q₂ i p j,
    fun i => begins P₁ S i η,smoothed_bound hr B P₁ S q₂ j w,
    fun k => withHigh_pure _ _ _ _,?_⟩
  filter_upwards [(continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes] with y hu hx
  have e : Box (argumentAt y) := argument_quarter _ _ hu hx
  exact ⟨fun i => inputs_read B P₁ S q₂ i y e,fun i => slope_read B P₁ S q₂ i.1 i.2 y e⟩

def Smooth (l : ℕ+) (τ r c : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∃ P S, Representative B P S r c

theorem all_turns (p : 0 ≤ c) (j : 0 ≤ η) (w : 8*c+4*η ≤ δ/2)
    (z : Smooth l τ (r+r) c) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), Inputs.Turns l τ hr η δ b := by
  filter_upwards [common_turn (budget_pos l (r+r) p j)] with b hb
  refine hb l τ r hr η δ ?_
  intro n M β C A old B
  obtain ⟨P,S,q⟩ := z old B
  exact ⟨_,_,_,linear hr B P S q p j w⟩

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
