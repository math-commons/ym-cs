import JetSplitHistory
import JetRelayGaussian
/-!
# The Gaussian approximation on the reference marks at a retained point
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

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

variable {s} {b c : ℝ}

open Inherited
namespace ReferencePair
variable (u : ReferencePair s b c)
variable (v : Resolution (s.otherCarry (u.fixed 0) (u.fixed 1)))
    {x : AngleSlot s.M → ℝ}

lemma even_direct (q : ‖x‖ ≤ s.p.c) : (v.directAt 4 x).im = 0 := by
  have r : ∀ i U V, ((s.other (u.fixed 0) (u.fixed 1)).φ i U).im =
      ((s.other (u.fixed 0) (u.fixed 1)).φ i V).im := by
    intro i
    fin_cases i
    · exact u.real 0
    exact u.real 1
  have h := v.real_prefix (u:=x) r q
  change (((s.other (u.fixed 0) (u.fixed 1)).weight:ℂ) * v.onBackground x).im = 0
  rw [Complex.mul_im,Complex.ofReal_im,h,mul_zero,zero_mul,add_zero]

lemma project (z w : ℂ) (e : w.im = 0) : ‖(z.re:ℂ) - w‖ ≤ ‖z-w‖ := by
  have a : (w.re:ℂ) = w := Complex.ext rfl (by rw [Complex.ofReal_im,e])
  rw [← a,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa using Complex.abs_re_le_norm (z - (w.re:ℂ))

lemma at_point (q : ‖x‖ ≤ s.p.c) :
    ‖u.principal (expPoint s.p.t x) - v.directAt 4 x‖ ≤ s.pairError b b 2 := by
  let y := s.other (u.fixed 0) (u.fixed 1)
  have h := v.direct_estimate (u:=x) q 2
  rw [y.cross_eq] at h
  exact (project _ _ (u.even_direct v q)).trans h

lemma at_identity : ‖u.principal 1‖ ≤ s.pairError b b 2 := by
  have p := (Complex.abs_re_le_norm _).trans (s.cross_bill (u.fixed 0) (u.fixed 1)).2
  rw [principal,evenPart,Complex.norm_real,Real.norm_eq_abs]
  exact p

#print axioms even_direct
#print axioms at_point
#print axioms at_identity
end ReferencePair
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
