import CloverShellBlockGridDominated
/-! Both the number of blocking steps and the number of microscopic cells per block diverge. -/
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

variable {θ : ℝ}

lemma power_grows (a : 0 < θ) (L : Period) :
    Tendsto (powerStride θ) (approach thermalNode L) atTop := by
  have v : Tendsto (fun q : Mesh 1 => q.a) (approach thermalNode L) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨spacing L,Eventually.of_forall fun q => q.pos⟩
  have t := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr a)).comp v
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [t.eventually (eventually_ge_atTop (j:ℝ))] with q h
  exact le_max_of_le_right (Nat.le_floor h)

theorem depth_grows (u : 1 < b) (a : 0 < θ) (L : Period) :
    Tendsto (gridDepth b θ) (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [(power_grows a L).eventually (eventually_ge_atTop (b^j))] with q h
  exact Nat.le_log_of_pow_le u h

lemma radix_grows (u : 1 < b) (a : 0 < θ) (L : Period) :
    Tendsto (radixStep b θ) (approach thermalNode L) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt u).comp (depth_grows u a L)

lemma radix_small (u : 1 < b) (a : 0 ≤ θ) (c : θ < 1) (L : Period) :
    Reaches L (radixStep b θ) 0 := by
  obtain ⟨_,e⟩ := radix_scale u a c 0
  exact (e L).small
end Unpaired

end YMCS.Marked.Shell
end
