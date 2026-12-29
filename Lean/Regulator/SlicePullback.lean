import LeftFrame
import PhysicalMatrix
import CriticalPullback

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

variable (y v : Space2 l M)

def leftAction (a : Space M) :=
  bare l M τ (normalizedAction β A) (lift a) (B.center (lift a))

def atRaw (a : Space M) (w : Space2 l M) := energy l M β τ A (a,w)

lemma chart (hb : 0 < β) :
    ∀ᶠ a in 𝓝 0, leftAction B a =ᶠ[𝓝 0] atRaw (l := l) (β := β) (τ := τ) (A := A) a ∘
        turn (selected B a) := by
  filter_upwards [selected_point B,(raw_tends.comp (selected_limit B)).eventually
    raw_recover.eventually_nhds] with a e p
  filter_upwards [(at_displaced (rawPoint (selected B a))).eventually p] with w z
  have q := z (raw_tree (raw_tree_point (selected B a)) _)
  rw [leftAction,as_charge hb,Function.comp_apply,atRaw,energy,testCost,turn_raw,q,e]

include old in
theorem congruence (t : ℝ) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ W : Form (leftAction B (atField t u)),
      ∀ v w, inner ℝ (W.op v) w =
        inner ℝ (physical B t u (frame (selected B (atField t u)) v))
          (frame (selected B (atField t u)) w) := by
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  have z : Tendsto (center B t) (𝓝 0) (𝓝 0) :=
    (small_field t).prodMk_nhds ((selected_limit B).comp (small_field t))
  filter_upwards [(small_field t).eventually (chart B hb),
    z.eventually ((regular_energy old).eventually (by simp)),
    (small_field t).eventually (zero_score B old)] with u c s d
  let a := atField t u
  let y := selected B a
  let f := atRaw (l := l) (β := β) (τ := τ) (A := A) a
  have p : ContDiffAt ℝ ω f (turn y 0) := by rw [turn_origin]; exact Stationary.fiber s
  have h : fderiv ℝ f (turn y 0) = 0 := by rw [turn_origin]; exact d
  have e : ∀ x v, inner ℝ (physical B t u x) v = fderiv ℝ (fderiv ℝ f) (turn y 0) x v := by
    intro x v
    rw [turn_origin,physical,Stationary.pairing,← Stationary.vertical s]
    rfl
  intro W
  exact pulled_second p (smooth_turn y) h e (Stationary.symmetric s) W.symm W.second c

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
