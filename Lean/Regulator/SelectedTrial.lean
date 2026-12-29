import SelectedTurn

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


def TrialFor (L : Lift l M) (B : Branch l M β τ A) (h : 0 < r) (D R D₀ δ b : ℝ) :=
  ∃ (T : TrialSeries l M) (J : (AngleSlot (fine l M) → ℝ) → ℂ),
    T.linear = L ∧ 0 < T.η ∧ JetOf b β A J ∧ Physical B T.pack T.linear b T.η J ∧
    Bounds T.pack T.linear D h R D₀ δ

variable (ht : 0 < τ)

variable {J₁ K₁ : ℝ} (N : Lift l M)
namespace Inputs

variable (hl : 2 ≤ l.val) (hb : 0 < b) (i : 0 < η) (j : η ≤ 1)
    (g : 0 < δ) (d : δ ≤ 1) (w : loss l r δ ≤ 1/4) (n : 0 ≤ K₁)

include hl hb ht i j g d w n
theorem select_trial (old : Solved τ (fine l M) β C A)
    (f : TrialInput.Supplied l τ h.le J₁ b)
    (v : JetPrice h.le K₁ b β A) (q : TurnFor L B h.le η δ b) :
    TrialFor L B h D (price l r K₁ J₁) (multiplier l r η D) δ b := by
  obtain ⟨U,c₁,c₂⟩ := f old B η i.le j
  obtain ⟨G,g₁,g₂⟩ := v
  obtain ⟨N,x₁,x₂,y₁,y₂,p⟩ := q
  have a := total_cost h.le L N x₁ y₁ d
  have t := actual h.le B U G L N c₂ a p
  have k : 1 ≤ price l r K₁ J₁ := le_max_left _ _
  have e : (combine N L G U η).Prices D h (price l r K₁ J₁) (multiplier l r η D) δ := by
    exact ⟨k,joint_cost h.le U G L N hl n g₁ c₁ a,x₁,x₂,fun i => (y₁ i).trans (by linarith),
      y₂,⟨g,d,w⟩,le_max_right _ _⟩
  obtain ⟨ρ,m₁,m₂,m₃,V,z⟩ := auxiliary old hb g k
  let T := combine N L G U η
  have z₁ := TrialCost.identify B h V old m₁ m₂ T e m₃ g₂ t z
  exact ⟨T.parts,_,rfl,i,g₂,TrialCost.physical B old ht T z₁ t,TrialCost.check_price h T e⟩

end Inputs
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
