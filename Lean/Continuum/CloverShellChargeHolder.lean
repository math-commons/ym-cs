import CloverShellChargeGrid
import CloverShellHolder
/-! One-direction Hölder bound with a shorter even repetition. The empty length can be odd, or fail to be a multiple of the cell width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical MatrixOrder ComplexOrder
open Matrix Torus.Bridge Torus.Bridge.Plane Torus.Bridge.Chart Torus.Bridge.Strip
open Torus.Vacuum Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open YMCS.StripPrice YMCS.StripPrice.Cut
namespace Unpaired
variable {i r j l s m d b : ℕ} {f : Probe}
variable {I J : Type} [Fintype I] [Fintype J]

theorem shorter {w : ℕ} {W : Cut.Boxes w} {x u v t : ℝ} (h : 0 < i) (p : 0 < x)
    {A : YMCS.StripPrice.Cut.Mat (W.heat v t).J}
    (a : W.tested u v t x A)
    (m : Cut.Mesh w u) (j : Cut.Mesh w v) (k : Cut.Mesh w t) (hi : side i ≤ u) :
    (x / W.Z u v t)^(2*i) ≤ sewn A i / Real.exp (side i / u * Real.log (W.Z u v t)) := by
  let z := W.Z u v t
  have b : 0 < z := W.pos _ _ _ m j k
  have y := div_pos p b
  have hv : W.Reads u v t (Real.exp (Real.log (x/z))) A := by
    change W.tested u v t (Real.exp (Real.log (x/z)) * z) A
    rwa [Real.exp_log y,div_mul_cancel₀ _ b.ne']
  obtain ⟨g,⟨d⟩⟩ := hv.data m j k
  have L := d.normalized ((side_min h).trans hi) (W.grid.spectrum _ _ _ m j k)
    ((sewn_norm (sewn_pos g i) h (show side i = 2*i from rfl)).unit.raise (side_pos h) hi)
  have q : Real.log (x/z) ≤ Real.log (sewn A i) / side i - v*t*W.P u v t := by
    change _ ≤ _ - v*t*W.grid.pressure u v t
    linarith only [L]
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left q (side_pos h).le)
  have c : Real.exp (side i * Real.log (x/z)) = (x/z)^(2*i) := by
    rw [show side i = ((2*i:ℕ):ℝ) by simp [side],Real.exp_nat_mul,Real.exp_log y]
  have D : side i * (v*t*W.P u v t) = side i / u * Real.log (W.Z u v t) := by
    rw [← W.den m j k,← mul_assoc (side i / u),div_mul_cancel₀ _ ((side_pos h).trans_le hi).ne']
  rw [c,mul_sub,mul_div_cancel₀ _ (side_pos h).ne',D,Real.exp_sub,Real.exp_log (sewn_pos g i)] at e
  exact e

end Unpaired

end YMCS.Marked.Shell
end
