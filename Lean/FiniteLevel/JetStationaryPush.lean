import JetStationaryModel
/-!
# Transport of the reference mark and the difference from the true conditional mean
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
variable (e : State r X z w.D.output w.F)
variable (x : Reference d.frame)

def reference (i : Fin 2) := extendPatch p (x.φ i ∘ w.lift)

lemma compatible (i : Fin 2) : OnOrbits p (x.φ i ∘ w.lift) :=
  center_orbits (w.step d).move w.edge.center (x.regular i).2

lemma price (i : Fin 2) :
    Runs p r.a w.D.output w.F X i (x.φ i ∘ w.lift) (r.leaf z w.F) := by
  have q := mul_pos r.pos ((w.step d).fee_pos ((w.step d).wp 0))
  exact ((x.size i).advance w.edge).weaken
    ((le_add_of_nonneg_right q.le).trans (r.leaf_step w.hz w.floor))

lemma transfer_fee (i : Fin 2) :
    Runs p r.a w.D.output w.F X i (fun U => w.means d i U - d.φ i (w.lift U))
      (r.B*(w.step d).fee ((w.step d).w 0)) := by
  have y := ((w.step d).conditional_regular (d.regular i).1 (d.regular i).2).2
  have o := diff_orbits (w.step d).move w.edge.center (d.regular i).2 y
  refine Carry.inject r.four ((w.step d).fee_pos ((w.step d).wp 0)).le o ?_
  obtain ⟨Q,q,h⟩ := (w.step d).fee_paid d.regular (w.step d).wp (w.step d).chart i
  have site : (w.step d).q i = address _ X i := rfl
  simp only [Function.comp_apply,site,address_parent] at q
  refine ⟨0,Q,q,fun u b k => ?_⟩
  simp only [sub_zero,w.edge.center.read (d.regular i).2 b]
  exact h u b k

theorem stationary_error (v : w.Follows d e) (i : Fin 2) :
    Runs p r.a w.D.output w.F X i (fun U => e.φ i U - w.reference d x i U)
      (r.oddLeaf z w.F) := by
  have q := ((x.error i).advance w.edge).sum (w.transfer_fee d i)
  refine (q.weaken (w.leaf_sum d)).agree 0 ?_
  intro U a
  rw [sub_zero,v.raw i U (in_patch a),reference,extend_on (w.compatible d x i) a]
  simp only [Function.comp_apply]
  change w.means d i U - x.φ i (w.lift U) =
    d.φ i (w.lift U) - x.φ i (w.lift U) + (w.means d i U - d.φ i (w.lift U))
  ring

#print axioms price
#print axioms transfer_fee
#print axioms stationary_error
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
