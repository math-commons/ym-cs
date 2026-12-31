import JetStationaryCompare
/-!
# Bilinearity for arbitrary decompositions into a reference and a remainder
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

lemma valid_subtract {M : Shape} {f g : Field M → ℂ}
    (u : Bounded f ∧ GaugeFixed f) (v : Bounded g ∧ GaugeFixed g) :
    Bounded (fun U => f U - g U) ∧ GaugeFixed (fun U => f U - g U) := by
  obtain ⟨C,m,a⟩ := u.1.bound
  obtain ⟨D,n,b⟩ := v.1.bound
  exact ⟨⟨u.1.meas.sub v.1.meas,C+D,add_nonneg m n,fun U =>
    (norm_sub_le _ _).trans (add_le_add (a U) (b U))⟩,
    fun s U => congrArg₂ (· - ·) (u.2 s U) (v.2 s U)⟩

namespace PairStep
variable {k : ℤ} (s : PairStep k)
  {f g h : Field (Cells.fine s.l s.M) → ℂ} (V : Field s.M)

lemma conditional_add (u : Bounded f) (v : Bounded g) :
    s.conditional (fun U => f U + g U) V = s.conditional f V + s.conditional g V := by
  unfold conditional
  rw [Inherited.marked_add s u v,add_div]

lemma cross_add (u : Bounded f) (v : Bounded g) (w : Bounded h) :
    s.cross (fun U => f U + g U) h V = s.cross f h V + s.cross g h V := by
  simp only [cross,add_mul]
  rw [s.conditional_add V (YMCS.MarkedIntegral.product u w)
    (YMCS.MarkedIntegral.product v w),s.conditional_add V u v]
  ring

lemma cross_add_right (u : Bounded f) (v : Bounded g) (w : Bounded h) :
    s.cross h (fun U => f U + g U) V = s.cross h f V + s.cross h g V := by
  rw [s.cross_comm,s.cross_add V u v w,s.cross_comm f h,s.cross_comm g h]

lemma shift_add (u : Bounded f) (v : Bounded g) :
    s.shiftAt (fun U => f U + g U) = s.shiftAt f + s.shiftAt g := by
  simp only [shiftAt,s.conditional_add _ u v,add_sub_add_comm]

#print axioms cross_add
#print axioms shift_add
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
