import RealizedScale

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

def axisPart (y : Site M) := degreePart 2 (fromDegree 2 (P.quad y))

include old in
theorem read_axis (hx : Box x) (p : 0 < θ)
    (m : TrialIdentity B P U θ η)
    (b : ∀ y, Starts 3 (P.rest y)) (c : ∀ y, Starts 3 (U y)) :
    SeriesGradient.total (axisPart P) x = (quadratic H η x:ℂ) := by
  have t : Tendsto (fun s : ℝ => ((0 : AngleSlot M → ℝ),s • x)) (𝓝[≠] 0)
      (𝓝 (0:Variables l M)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds (line_tends x))
  have f := box_arg (0 : AngleSlot M → ℝ) x (by intro i; simp) hx
  have g := Degrees.inside _ f (x := 1/4) (by norm_num)
  have k := (trial_second B x H old (η := η) p).sub
    ((total_error _ f b).add (total_error _ g c))
  rw [add_zero,sub_zero] at k
  refine Jet.read_leading (d := 2) (fun j => fromDegree 2 (P.quad j)) x hx (k.congr' ?_)
  filter_upwards [t.eventually m] with s e
  have z : argument (0 : AngleSlot M → ℝ) (0 : Slot l M → ℝ) = 0 := by
    funext j; cases j <;> simp [argument]
  have y : (∑ i, evaluateReal (fromDegree 2 (P.quad i)) 0) = 0 :=
    sum_eq_zero fun i _ => zero_origin (order_cut (P.quad i) 2)
  rw [← show combinedAt P U 0 (s • x) = _ from e,
    ← show combinedAt P U 0 0 = (trial B θ η 0 0 : ℂ) from m.self_of_nhds,combinedAt,combinedAt,lowAt,lowAt,
    z,smul_zero,total_origin b,total_origin c,y,axial_argument,smul_comm (1/4:ℝ) s]
  simp only [SeriesGradient.total]
  ring

include s e in
theorem axis_price (cap : Reference P L D h R D₀ δ) (j : Site M) :
    cost (w loc h.le {Slice.corner l M j}) (axisPart (adjusted P L ρ) j) ≤ R := by
  have f := price_at s e (w loc h.le {Slice.corner l M j}) (P.quad j) 0
  rw [cap.quadratic,pow_zero,one_mul] at f
  unfold axisPart degreePart fromDegree
  refine (select_bound _ (· = 2) _).trans ?_
  refine (select_bound _ (2 ≤ ·) _).trans ?_
  exact f.trans (cap.quad j)

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
