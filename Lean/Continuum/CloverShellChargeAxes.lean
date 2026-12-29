import CloverShellChargeActual
/-! Apply the signed estimate in the transverse directions while retaining the untested lengths. -/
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

lemma readout_nn (β : ℝ) (k : ℤ) (N : Shape) (f : Probe) : 0 ≤ readout β k N f :=
  norm_nonneg _

theorem shorten_zero (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : block r 0 f)
    (hm : span r i ≤ m) (hs : 2*(r+1) ≤ s) (hd : 2*(r+1) ≤ d) :
    readout β k (dim s m d) f ^ (2*i) ≤
      readout β k (dim s (span r i) d) (expand r 0 i f) *
        Real.exp (penalty β k m (span r i) s d) := by
  rw [change_first p k _ _ _ f,change_first p k _ _ _ (expand _ _ _ _),rename_expand]
  exact signed_step p k h (z.rename first) hm hs hd

theorem shorten_one (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : block r 1 f)
    (hd : span r i ≤ d) (hm : 2*(r+1) ≤ m) (hs : 2*(r+1) ≤ s) :
    readout β k (dim s m d) f ^ (2*i) ≤
      readout β k (dim s m (span r i)) (expand r 1 i f) *
        Real.exp (penalty β k d (span r i) m s) := by
  rw [change_second p k _ _ _ f,change_second p k _ _ _ (expand _ _ _ _),rename_expand]
  exact signed_step p k h (z.rename second) hd hm hs

lemma chain {x y z u v : ℝ} (p : 0 ≤ x) (c d : ℕ)
    (h : x^c ≤ y * Real.exp u) (g : y^d ≤ z * Real.exp v) :
    x^(c*d) ≤ z * Real.exp (v + d*u) := by
  rw [pow_mul,Real.exp_add,Real.exp_nat_mul,← mul_assoc]
  refine (pow_le_pow_left₀ (pow_nonneg p _) h d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right g (pow_nonneg (Real.exp_pos _).le _)

end Unpaired

end YMCS.Marked.Shell
end
