import CloverShellLayoutValue
/-! A one-direction finite size estimate at every signed level for the actual lattice measure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

theorem signed_time (p : 0 ≤ β) (k : ℤ) (a b d : ℕ) (h : 0 < i) (t : block r 2 f)
    (e : r+1+2*(2*i) ≤ s) (y : 0 ≤ C)
    (c : readout β k (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (penalty β k (2*i) (span r i) a b) < C^(2*i)) :
    ((2*i:ℕ):ℝ) * ‖expectation β k (sample (dim s a b) f) -
      expectation β k (sample (dim (s+d) a b) f)‖ *
      Real.exp (penalty β k (2*i) (s+d) a b) ≤
      (C + readout β k (dim s a b) f)*d := by
  have u := (entry_limit p k (dim (span r i) a b) (expand r 2 i f)).mul (Real.continuous_exp.continuousAt.tendsto.comp
    (penalty_limit p k (2*i) (span r i) a b))
  refine le_of_tendsto_of_tendsto
    (((pair_limit p k _ _ f).const_mul _).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit p k (2*i) (s+d) a b)))
    (((entry_limit p k _ f).const_add C).mul_const _) ?_
  filter_upwards [u.eventually (gt_mem_nhds c)] with j g
  exact raw_time p k.natAbs j a b d h t e y (le_of_lt g)

end Unpaired

end YMCS.Marked.Shell
end
