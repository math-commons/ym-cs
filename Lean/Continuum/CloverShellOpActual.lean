import CloverShellOpRaw
/-! Remove the polynomial approximation for every finite string with signed normalization. No limit in the number of cells is used. -/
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

variable {s d : ℕ}

def heatZ (β : ℝ) (k : ℤ) (s a b : ℕ) := (Z (dim s a b) β k).re

lemma raw_norm_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) (f : Probe) :
    Tendsto (fun j => ‖rawZ β k.natAbs j N f‖) atTop
      (𝓝 (readout β k N f * (Z N β k).re)) := by
  refine ((entry_limit p k N f).mul (signed_limit p k N)).congr fun j => ?_
  exact div_mul_cancel₀ _ (signed_pos p _ _ _).ne'

theorem stack_actual (p : 0 ≤ β) (k : ℤ) (a b : ℕ) (h : 0 < i)
    (x : Stack r) (u : 0 < d) (e : s = x.steps+1+d) :
    (readout β k (dim s a b) x.probeAt * heatZ β k s a b)^(2*i) ≤
      x.bill (fun f => readout β k (dim (span r i) a b) (expand r 2 i f)) *
        heatZ β k (span r i) a b ^ x.count *
        heatZ β k (2*i) a b ^ x.gaps * heatZ β k d a b ^ (2*i) := by
  rw [← Stack.scalar]
  have v := x.limit (F:=atTop) (u:=fun j f =>
    ‖rawZ β k.natAbs j (dim (span r i) a b) (expand r 2 i f)‖)
    (v:=fun f => readout β k (dim (span r i) a b) (expand r 2 i f) * heatZ β k (span r i) a b)
    (fun f => raw_norm_limit p k _ _)
  exact le_of_tendsto_of_tendsto' ((raw_norm_limit p k _ _).pow (2*i))
    ((v.mul ((signed_limit p k _).pow x.gaps)).mul ((signed_limit p k _).pow (2*i)))
    (fun j => stack_raw p k.natAbs j a b h x u e)

end Unpaired

end YMCS.Marked.Shell
end
