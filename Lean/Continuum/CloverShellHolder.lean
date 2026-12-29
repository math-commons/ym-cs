import CloverShellPureReading
import CellChessboard
import StripHolder
/-! Exact integer Hölder step. Aligning the empty length with the repeated occupied panels removes the thin-box price. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}

theorem repeated {R : ℕ} {W : YMCS.StripPrice.Cut.Boxes R} {x : ℝ} (h : 0 < i) (p : 0 < x)
    {A : Mat (W.heat (side i) (side i)).J}
    (a : W.tested (side i) (side i) (side i) x A) :
    (x / W.Z (side i) (side i) (side i))^(2*i) ≤
      sewn A i / W.Z (side i) (side i) (side i) := by
  let z := W.Z (side i) (side i) (side i)
  have m := even_mesh R h
  have b : 0 < z := W.pos _ _ _ m m m
  have y := div_pos p b
  have v : W.Reads (side i) (side i) (side i) (Real.exp (Real.log (x/z))) A := by
    change W.tested (side i) (side i) (side i) (Real.exp (Real.log (x/z)) * z) A
    rwa [Real.exp_log y,div_mul_cancel₀ _ b.ne']
  obtain ⟨g,⟨d⟩⟩ := v.data m m m
  have L := d.normalized (side_min h) (W.grid.spectrum _ _ _ m m m)
    (sewn_norm (sewn_pos g i) h (show side i = 2*i from rfl)).unit
  have q : Real.log (x/z) ≤ Real.log (sewn A i) / side i -
      side i * side i * W.grid.pressure (side i) (side i) (side i) := by linarith
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left q (side_pos h).le)
  have t : Real.exp (side i * Real.log (x/z)) = (x/z)^(2*i) := by
    rw [show side i = ((2*i:ℕ):ℝ) by simp [side],Real.exp_nat_mul,Real.exp_log y]
  rw [t] at e
  exact (le_div_iff₀ b).mpr ((mul_le_mul_of_nonneg_right e b.le).trans_eq (exit_value W g h m m))

end YMCS.Marked.Shell
end
