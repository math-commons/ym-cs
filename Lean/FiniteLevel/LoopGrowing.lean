import LoopFifth
/-!
# Triviality of balanced spatial loops with perimeter to the fifth below the coupling scale
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut.MomentCap LocalDet SiteCut.Near Vacuum.Forest Real

theorem growing (h : Refinement W β) (l : ℕ) (D : ∀ j, Spatial (W j))
    (bal : ∀ᶠ j in atTop, (D j).balanced)
    (small : Tendsto (fun j => ((D j).word.length:ℝ)^5 / β j) atTop (𝓝 0)) :
    Tendsto (fun j => expectation (β j) l (D j).value) atTop (𝓝 1) := by
  obtain ⟨Q,p⟩ := prices (by norm_num : (0:ℝ) < 1)
  obtain ⟨A,size⟩ := h.size
  have z := accuracy_top.comp h.grows
  have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp z
  have s : Tendsto (fun j => 3 * exp (-accuracy (β j))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using t.const_mul 3
  have r : Tendsto (fun j => Adaptive.errorAt (β j) (D j).word.length) atTop (𝓝 0) := by
    have a := ((small.add (Adaptive.fifth_log.comp h.grows)).const_mul 408).add (t.const_mul 24)
    simpa only [Function.comp_def,mul_zero,zero_add,Adaptive.errorAt,add_div] using a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ r
  have half : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [bal,h.even,size,h.grows.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1),
    h.grows.eventually (eventually_ge_atTop (2 * ((l:ℤ).natAbs:ℝ) * curvatureCost)),
    h.grows.eventually (sufficient (l:ℤ) Q A),s.eventually (ge_mem_nhds half),
    (residue_zero.comp z).eventually (ge_mem_nhds half)] with j b d u a g y v w c
  exact Adaptive.finite (D j) d b p a g (by unfold margin; linarith only [y])
    (v _ u) w c

theorem Converges.growing (t : Converges β l C φ P) (h : Refinement W β) (i : ℕ)
    (bal : ∀ᶠ j in atTop, (C j i).balanced)
    (small : Tendsto (fun j => ((C j i).word.length:ℝ)^5 / β j) atTop (𝓝 0)) :
    Joint.operator P i = 1 :=
  t.identity (WilsonLoop.growing h l (fun j => C j i) bal small)

#print axioms growing
#print axioms Converges.growing

end YMCS.Torus.WilsonLoop
