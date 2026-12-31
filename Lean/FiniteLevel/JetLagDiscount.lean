import JetLagRaw
/-!
# Discounting the earlier part of the incoming response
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

namespace PairStep.Split
open Carry Inherited YMCS.Curvature.Scales Torus.ParityClover.Flow
variable {s : PairStep 1} {a : Inherited s} (p : Split a) (q : Terms p)

variable {x : ℝ} {f : s.InputField} {g : Fin 2 → s.InputField}
    (h : s.TestField 0 f (x*p.smallBond)) (d : ∀ i, s.TestField i (g i) (x*p.smallLeaf))


include h d in
theorem discounted (hx : 0 ≤ x) :
    |p.response f g| ≤ x * testsPrice p := by
  have m := (Complex.abs_im_le_norm _).trans (s.shift_bill h).1
  have w := (Complex.abs_im_le_norm _).trans (s.cross_bill (p.ref.fixed 0) (d 1)).2
  have k := (Complex.abs_im_le_norm _).trans (s.cross_bill (d 0) (p.ref.fixed 1)).2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m w)) k).trans ?_)
  have u := weight_pos p.carry.pos
  have b := weight_pos (p.ref.fixed 0).pos
  have t := powerPrice_pos s.p.room.scale 4
  have z := powerPrice_pos s.p.room.scale 6
  have a := output_pos s
  have sc (y : ℝ) : Carry.weight (x*y) = x*Carry.weight y := by unfold Carry.weight; ring
  rw [testsPrice,passedCost,directCost,sc,sc]
  apply le_of_sub_nonneg
  ring_nf
  positivity

def recent (f : s.InputField) (g : Fin 2 → s.InputField) :=
  p.response (fun U => p.deviation U - f U) (fun i U => p.ref.δ i U - g i U)

include h d in
lemma remove_earlier : p.full = p.recent f g + p.response f g := by
  have a := (valid_subtract p.inherited.valid h.valid).1
  have b i := (valid_subtract (p.ref.small i).valid (d i).valid).1
  have e := s.shift_add a h.valid.1
  have u := s.cross_add_right 1 (b 1) (d 1).valid.1 (p.ref.fixed 0).valid.1
  have v := s.cross_add 1 (b 0) (d 0).valid.1 (p.ref.fixed 1).valid.1
  simp only [sub_add_cancel] at e u v
  unfold full recent response ReferencePair.δ deviation
  rw [e,u,v]
  simp only [Complex.add_im]
  ring

#print axioms discounted
#print axioms remove_earlier
end PairStep.Split
end YMCS.Marked.XJ.Match.Compatible
end
