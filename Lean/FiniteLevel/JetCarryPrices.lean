import JetCarryLayer
/-!
# Applying the propagation estimates to the actual chart of an edge
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)

lemma leaf_price (i : Fin 2) : (w.step d).w i ≤ r.K * units z w.F :=
  r.leaf_size w.hz w.floor

lemma bond_price : (w.old d).w 0 ≤ r.budget * units z w.F * exp (-(2*r.c*w.x)) :=
  r.bond_size w.hz w.floor

lemma new_price : (w.step d).birthCost ≤ r.fresh z w.F := by
  have f := w.fp
  have t := correction_pos p
  have u := units_pos w.hz f
  have a := r.K_pos
  have q : 3*r.c*w.x ≤ (w.step d).separation := w.gap
  change (w.step d).w 0 * (w.step d).w 1 * (4 * exp (-(w.step d).separation) *
    (correctionPrice p / w.F)) ≤ _
  have h := (w.step d).wp 1
  calc
    _ ≤ r.K * units z w.F * (r.K * units z w.F) *
        (4 * exp (-(3*r.c*w.x)) * (correctionPrice p / w.F)) := by
      gcongr
      · exact w.leaf_price d 0
      · exact w.leaf_price d 1
    _ = _ := by
      unfold Rule.fresh Rule.pairFactor x units
      field_simp

def means (i : Fin 2) := (w.step d).conditional (d.φ i)
def connected := (w.old d).combined

theorem means_run (i : Fin 2) :
    Runs p r.a w.D.output w.F X i (w.means d i) (r.leaf z w.F) := by
  refine Runs.weaken (b:=r.costAfter w.β (r.leaf z w.β)) ?_ (r.leaf_step w.hz w.floor)
  exact (w.step d).run_mean r.four w.edge d.regular (w.step d).wp (w.step d).chart i
    rfl (d.marks i)

theorem connected_run :
    Runs p r.a w.D.output w.F X 0 (w.connected d) (r.bond z w.F) := by
  have h := (w.old d).run_combined r.four w.edge rfl rfl d.bond
  refine h.weaken (le_trans ?_ (r.bond_step w.hz w.floor))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.new_price d) r.pos.le)

#print axioms new_price
#print axioms means_run
#print axioms connected_run
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
