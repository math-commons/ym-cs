import TrialVariation
import TrialExpansion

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

lemma solve_axis (i : Slot l M) (d : ℝ) :
    (∑ j, basis W i j • ((d * W.op (vector x) j.1 j.2:ℝ):ℂ)) = ((d*x i:ℝ):ℂ) := by
  have e : ∑ j, W.op (vector x) j.1 j.2 * basis W i j = x i := by
    rw [← apply_inverse,left]
    rfl
  conv_rhs => rw [← e]
  rw [mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [Complex.real_smul,← Complex.ofReal_mul]
  ring_nf

theorem cancels (a : 4*P.coefficient*η^2 = -1)
    (q : ∀ y, Box y → quadValue P y = (quadratic W η y:ℂ)) :
    Cancels W P := by
  filter_upwards [boxes.eventually_nhds] with y hy
  refine ⟨fun j => (η^2 * W.op (vector y) j.1 j.2:ℝ),?_,?_⟩
  · intro j
    have e : HasDerivAt (fun s => (quadratic W η (bump y j s):ℂ))
        ((η^2 * W.op (vector y) j.1 j.2:ℝ):ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (gradient W y j)
    have k : Tendsto (bump y j) (𝓝 0) (𝓝 y) :=
      (continuous_snd.tendsto ((0:AngleSlot M → ℝ),y)).comp (bump_pair 0 y j)
    exact e.congr_of_eventuallyEq ((k.eventually hy).mono fun _ f => q _ f)
  intro i
  rw [solve_axis,Complex.real_smul,← Complex.ofReal_mul,← mul_assoc,a]
  simp

include old in
lemma true_quadratic (hx : Box x) (p : 0 < θ)
    (m : TrialIdentity B P U θ η) (a : ∀ y, degreePart 2 (P.quad y) = P.quad y)
    (b : ∀ y, Starts 3 (P.rest y)) (c : ∀ y, Starts 3 (U y)) :
    quadValue P x = (quadratic H η x:ℂ) := by
  have t : Tendsto (fun s : ℝ => ((0 : AngleSlot M → ℝ),s • x)) (𝓝[≠] 0)
      (𝓝 (0:Variables l M)) := by
    have k : Tendsto (fun s : ℝ => s • x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({(0:ℝ)}ᶜ)) ((continuous_id.smul (continuous_const (y := x))).tendsto 0))
    exact tendsto_const_nhds.prodMk_nhds k
  refine tendsto_nhds_unique (expansion P U x hx a b c)
    ((trial_second B x H old p).congr' ?_)
  filter_upwards [t.eventually m] with s e
  rw [show combinedAt P U 0 (s • x) = _ from e,
    show combinedAt P U 0 0 = _ from m.self_of_nhds]
  rfl

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
