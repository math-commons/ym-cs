import SignedFiveLocality
/-! The probability of a bad outgoing face is small wherever the input patch is calm. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}

lemma Forces.kernel (h : Forces x t f) (p : 0 ≤ s)
    (a : 0 ≤ v) (d : (coarseLimit l v ρ)^2/2 ≤ t)
    (U : Field (Cells.fine l M)) (g : Calm U (Cells.start l x) (reachFace l) v) :
    (pulled l p f).w U ≤ noiseCost M s ρ := by
  rw [← spikes_avg s ρ U]
  refine integral_mono (Comparison.Test.joint_int (Cut.whole l M) f p U)
    (spikes_int s ρ U) fun V => ?_
  by_cases z : f.w V = 0
  · rw [Comparison.Test.joint,z,mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Cut.kernel_nn s U V)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  obtain ⟨i,j,y⟩ := h V z
  have u : ¬ LowNoise U V ρ := fun w => not_lt_of_ge ((one_face w a x g i j).trans d) y
  unfold LowNoise at u
  push Not at u
  obtain ⟨e,b⟩ := u
  exact (Comparison.Test.joint_le _ _ _ _ _).trans (spikes_pay p U V e b)

lemma Forces.leak (h : Forces x t f) (p : 0 ≤ s)
    (a : 0 ≤ v) (d : (coarseLimit l v ρ)^2/2 ≤ t)
    (U : Field (Cells.fine l M)) (g : cost (spanFine l) U ≤ v) :
    patchPay l p x f U ≤ noiseCost M s ρ :=
  h.kernel p a d _ (nearby_faces U _ a g)

end YMCS.Marked.Shell.LocalPhase
end
