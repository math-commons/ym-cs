import CloverShellChargeHolder
/-! Unequal-length signed chess step. Only the empty traces occur in the exponential correction. -/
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

def entry (β : ℝ) (l j : ℕ) (N : Shape) (f : Probe) :=
  ‖rawZ β l j N f‖ / Chart.signedSum β l j N

def resizeLog (w : Shape → ℝ) (s u a b : ℕ) :=
  Real.log (w (dim u a b)) - (u:ℝ) / s * Real.log (w (dim s a b))

lemma side_div (r s i : ℕ) : side i / units r s = (span r i:ℝ) / s := by
  rw [units,div_div_eq_mul_div,span,Nat.cast_mul]
  simp [side]

theorem single_step (p : 0 ≤ β) (l j : ℕ) (h : 0 < i) (z : block r 2 f)
    (hs : span r i ≤ s) (hm : 2*(r+1) ≤ m) (hd : 2*(r+1) ≤ d) :
    entry β l j (dim s m d) f ^ (2*i) ≤
      entry β l j (dim (span r i) m d) (expand r 2 i f) *
        Real.exp (resizeLog (Chart.signedSum β l j) s (span r i) m d) := by
  have w := (span_large r h).trans hs
  obtain ⟨T⟩ := charged_grid p l j r
  obtain ⟨A,x,y⟩ := T.occupied m d w z
  have e := signed_pos p l j (dim (span r i) m d)
  suffices (‖rawZ β l j (dim s m d) f‖ / Chart.signedSum β l j (dim s m d)) ^ (2*i) ≤
      ‖rawZ β l j (dim (span r i) m d) (expand r 2 i f)‖ /
        Real.exp ((span r i:ℝ)/s * Real.log (Chart.signedSum β l j (dim s m d))) by
    unfold entry resizeLog
    rw [Real.exp_sub,Real.exp_log e,← mul_div_assoc,div_mul_cancel₀ _ e.ne']
    exact this
  rcases (norm_nonneg (rawZ β l j (dim s m d) f)).eq_or_lt with q|q
  · rw [← q,zero_div,zero_pow (by omega : 2*i ≠ 0)]
    positivity
  have hi := units_mono hs r
  rw [units_span] at hi
  have t := shorter (W:=T.W) h q x (units_mesh w) (units_mesh hm) (units_mesh hd) hi
  rw [T.eq,ticks_units,ticks_units,ticks_units,side_div] at t
  exact t.trans (div_le_div_of_nonneg_right (y i h) (Real.exp_pos _).le)

end Unpaired

end YMCS.Marked.Shell
end
