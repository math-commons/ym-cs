import CloverShellSmoothLimit
/-! Order h weighted differences at every nonnegative level for the actual signed measure. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}

theorem signed_high (p : 0 ≤ β) (l a b d : ℕ) (t : 0 < i) (z : block r 2 f)
    (e : r+1+(2*i+2*i*h) ≤ s) (y : 0 ≤ C)
    (c : readout β l (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (penalty β l (2*i) (span r i) a b) < C^(2*i)) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (weightedRead β l a b (2*i) f) h s‖ ≤ C*(d:ℝ)^h := by
  have u := (entry_limit p (l:ℤ) (dim (span r i) a b) (expand r 2 i f)).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit p (l:ℤ) (2*i) (span r i) a b))
  rw [Int.natAbs_natCast] at u
  have v := variation_limit (a:=fun j => scaledRaw β l j a b (2*i) f) d h s
    (scaled_limit p l a b (2*i) f)
  refine le_of_tendsto (v.norm.const_mul _) ?_
  filter_upwards [u.eventually (gt_mem_nhds c)] with j g
  exact raw_high p l j a b d t z e y (le_of_lt g)

end Unpaired

end YMCS.Marked.Shell
end
