import TorusMarkUniform
/-! A diagonal clover is a positive matrix square. This fact concerns the observable itself. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Matrix
open scoped MatrixOrder ComplexOrder

lemma diagonal_positive (g : 0 ≤ β) (U : Field N) (x : Site N) (i : Axis) :
    0 ≤ Y β U x (diag i) := by
  have h : (clover U x i * clover U x i).PosSemidef := by
    simpa only [clover_selfadjoint] using posSemidef_self_mul_conjTranspose (clover U x i)
  have p : 0 ≤ (β:ℂ)/2 := by
    rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (by positivity)
  exact mul_nonneg p h.trace_nonneg

lemma component_range (U : Field N) (x : Site N) (i : Axis) :
    let A := blades U x i
    0 ≤ component A A ∧ component A A ≤ 1 := by
  have t := (Complex.nonneg_iff.mp (diagonal_positive (show (0:ℝ) ≤ 1 by norm_num) U x i)).1
  rw [component_eq,Complex.ofReal_one,one_mul,Complex.ofReal_re] at t
  exact ⟨t,(le_abs_self _).trans (component_le _ _)⟩

lemma component_cont (x : Site N) (i j : Axis) :
    Continuous (fun U => component (blades U x i) (blades U x j)) := by
  have a (i : Axis) (t : Corners) : Continuous (fun U => blades U x i t) :=
    leaf_continuous _ _ _ _ _
  have c : Continuous loss := continuous_const.sub continuous_half
  have p (i : Axis) : Continuous (fun U => plaquettes (blades U x i)) :=
    (continuous_finsetSum _ fun t _ => c.comp (a i t)).div_const _
  have q : Continuous (fun U => mismatch (blades U x i) (blades U x j)) :=
    (continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      c.comp ((a i s).inv.mul (a j t))).div_const _
  exact ((p i).add (p j)).sub (((p i).mul (p j)).add q)

end YMCS.Marked.Stencil
end
