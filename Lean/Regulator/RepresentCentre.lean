import CentreAngles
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

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (rate : s₀ ≤ r*(1/l.val)) (T : Fields M)
  (cut : Rows (fineMark M) (fineMark M) hr c T) (small : c ≤ 1)
  (ang : ConversionAt Angular.test (t/2) T)
  (p₀ : 0 < t) (pos : 0 < σ) (edgeCost : Real.exp (r*3) * (σ⁻¹*(t/2)) ≤ 1)
variable {F₀ : Axis → Series Axis} (rc : ScoreRows.Recipe σ b F₀)
  (hb : 0 < b) (hz : 0 ≤ D) (sm : D ≤ b)
  (Z : Displacement l M) (paid : Rows (markAt l M) (TwoFields.corners l M) hs D Z)

def encodes (t σ : ℝ) (A : WilsonFree.Input (fine l M) (AngleSlot M))
    (F : Field M → Field (fine l M)) :=
  ∀ᶠ U in 𝓝 (1 : Field M), ∀ hu : Box (Link.angular (t/2) U), ∃ y,
    WilsonFree.Reads A (unitPoint _ hu) y ∧ WilsonFree.chart σ y = F U

include cut small ang p₀ in
lemma centre_raw (rep : ReadsCenter B t Y) :
    ∀ᶠ U in 𝓝 (1 : Field M), ∀ hu : Box (Link.angular (t/2) U), ∃ y : Space2 l M,
      rawPoint y = B.center U ∧
      ∀ j, evaluate (unitPoint _ hu) (centered Y T j) = (y j.1 j.2:ℂ) := by
  have q := (enter_limit M t).comp (angle_tends (half_pos p₀))
  filter_upwards [q.eventually rep,((small_field t).comp q).eventually (selected_point B),
    enter_recovers (M := M) p₀] with U d v e hu
  have hw := enter_box ang _ hu (fun i => (row_norm _ _ _ _ cut i).trans small)
  refine ⟨selected B (atField t (enter t (Link.angular (t/2) U))),?_,?_⟩
  · change rawPoint (selected B (atField t (enter t (Link.angular (t/2) U)))) =
      B.center (lift (atField t (enter t (Link.angular (t/2) U)))) at v
    rw [e] at v
    exact v
  intro j
  have a := read_enter hr _ T cut small ang hu hw (Y j)
  rw [← Scalar.read _ _ hu] at a
  exact a.trans (d hw j)

include rate cut small ang p₀ hb sm rc in
theorem centre_represents (rep : ReadsCenter B t Y) (bound : Rows loc (rawMark l M) hr D Y) :
    WilsonFree.Fits (TwoFields.corners l M) hs (centreAngles (centered Y T) b F₀) 1 ∧
    encodes t σ (centreAngles (centered Y T) b F₀) B.center := by
  have cp := centered_cost hr Y hs rate T cut small bound
  refine ⟨centre_bound hs rc hb sm _ cp,?_⟩
  filter_upwards [centre_raw hr B Y T cut small ang p₀ rep] with U h hu
  obtain ⟨y,f,p⟩ := h hu
  obtain ⟨z,a,c⟩ := read_centre hs rc hb sm _ cp _ y p
  exact ⟨z,a,c.trans f⟩

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
