import RawVariations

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

def raw := hessian (energy l M β τ A) (view B ρ η u x)

variable (a : ContDiffAt ℝ ω (energy l M β τ A) (view B ρ η u x))

include s a in
lemma entry :
    HasDerivAt (fun t => deriv
      (fun v => (trial B ρ η u (bump (bump x j t) k v) : ℂ)) 0)
      (↑(η^2 * raw B u x (ρ := ρ) (η := η) (pulse j.1 j.2) k.1 k.2)) 0 := by
  have g := (second_score B u x j k a).const_mul (ρ^2)⁻¹
  have f := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) g
  refine (f.congr_deriv ?_).congr_of_eventuallyEq ?_
  · apply congrArg Complex.ofReal
    rw [← Stationary.pairing,direction,direction,map_smul,real_inner_smul_left,real_inner_smul_right,test_axis]
    unfold raw
    field_simp
    rfl
  have line : Tendsto (fun t => view B ρ η u (bump x j t)) (𝓝 0) (𝓝 (view B ρ η u x)) := by
    have t := (along (ρ := ρ) (η := η) B u x j).continuousAt.tendsto
    rw [high_bump,zero_smul,add_zero] at t
    exact tendsto_const_nhds.prodMk_nhds t
  filter_upwards [line.eventually (a.eventually (by simp))] with t h
  exact (first B u _ k h).deriv

include s a in
theorem jacobian :
    HasDerivAt (fun t => physicalGradient W B P ρ η u (bump x j t) i)
      (Complex.ofReal ((-4*P.coefficient*η^2) * inverse W
        (raw B u x (ρ := ρ) (η := η) (pulse j.1 j.2)) i.1 i.2)) 0 := by
  have f := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (entry B u x s j k a).const_smul (basis W i k)
  refine (f.const_smul (4*P.coefficient)).neg.congr_deriv ?_
  rw [apply_inverse]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  ring

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
