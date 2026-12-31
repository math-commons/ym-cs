import JetRefineExtract
import JetRefineInput
/-!
# Errors for the weighted quadratic fields on every clipped draw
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

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

abbrev Draw (s : PairStep k) (j : ℕ) := Free s.l s.M ⊕ Fin j → Colour.Triple

def markQuad (i : Fin 2) (X : Draw s 2) :=
  (s.w i:ℂ) * quadField v.probes v.P BoundMarks.tag (factors s) v.spare i X

def bondQuad (X : Draw s 1) :=
  (a.w 0:ℂ) * quadField v.mixed v.P BoundMarks.tag (jointFactors a) v.spare 0 X

def markProbe (f : s.InputField) (m : ℕ) (X : Draw s 2) :=
  s.response (s.probeCore v.pair) f m (BoundMarks.highClip v.P X)

def bondProbe (f : s.InputField) (m : ℕ) (X : Draw s 1) :=
  s.response (s.probeCore v.carry) f m (BoundMarks.highClip v.P X)

lemma mark_bound (i : Fin 2) (X : Draw s 2) : ‖v.markQuad i X‖ ≤ s.w i := by
  rw [markQuad,← Response.Y_two,probes,factors,BoundMarks.marked_piece,v.temp,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (s.wp i)]
  exact mul_le_of_le_one_right (s.wp i).le (s.piece_size v.pair i _
    (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X))

variable {m : ℕ} {C : ℝ} {g : s.InputField}

theorem mark_probe (i : Fin 2) (b : 1 ≤ s.β)
    (e : s.Near (s.φ i) g (C / s.β^(4*m))) (X : Draw s 2) :
    ‖v.markQuad i X - v.markProbe g m X‖ ≤ (s.w i + 2*C) / s.β^(2*m) := by
  rw [markQuad,← Response.Y_two,probes,factors,BoundMarks.marked_piece,v.temp]
  exact s.extract v.pair i _ (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X)
    (s.wp i) b m e

theorem bond_probe (b : 1 ≤ s.β) (e : s.Near (a.field 0) g (C / s.β^(4*m))) (X : Draw s 1) :
    ‖v.bondQuad X - v.bondProbe g m X‖ ≤ (a.w 0 + 2*C) / s.β^(2*m) := by
  rw [bondQuad,← Response.Y_two,mixed,jointFactors,BoundMarks.marked_piece,v.temp]
  exact s.extract v.carry 0 _ (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P X)
    (a.wp 0) b m e

#print axioms mark_bound
#print axioms mark_probe
#print axioms bond_probe
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
