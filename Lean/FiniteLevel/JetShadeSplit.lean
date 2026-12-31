import JetShadeCost
/-!
# Polarization of the actual conditional integrals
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

open YMCS.Curvature.Scales
variable {f g : Field (Cells.fine s.l s.M) → ℂ} {b c : ℝ}

lemma split_conditional (h : Bounded f ∧ GaugeFixed f) (V : Field s.M) :
    s.conditional f V = s.conditional (evenPart f) V + s.conditional (oddPart f) V := by
  have t := valid_parts h
  unfold conditional
  rw [← add_div,← Inherited.marked_add s t.1.1 t.2.1,show
    (fun U => evenPart f U + oddPart f U) = f from funext (split_parts f)]

lemma split_shift (h : Bounded f ∧ GaugeFixed f) :
    s.shiftAt f = s.shiftAt (evenPart f) + s.shiftAt (oddPart f) := by
  rw [shiftAt,shiftAt,shiftAt,s.split_conditional h,
    ← add_sub_add_comm,split_parts]

lemma split_left (h : Bounded f ∧ GaugeFixed f) (m : Bounded g) (V : Field s.M) :
    s.cross f g V = s.cross (evenPart f) g V + s.cross (oddPart f) g V := by
  have t := valid_parts h
  have a := YMCS.MarkedIntegral.product t.1.1 m
  have d := YMCS.MarkedIntegral.product t.2.1 m
  have q : s.conditional (fun U => f U*g U) V =
      s.conditional (fun U => evenPart f U*g U) V +
        s.conditional (fun U => oddPart f U*g U) V := by
    unfold conditional
    rw [← add_div,← Inherited.marked_add s a d]
    simp only [← add_mul,split_parts]
  rw [cross,cross,cross,q,s.split_conditional h]
  ring

lemma cross_comm (f g : Field (Cells.fine s.l s.M) → ℂ) (V : Field s.M) :
    s.cross f g V = s.cross g f V := by
  simp only [cross,mul_comm]

lemma split_cross (h : Bounded f ∧ GaugeFixed f) (m : Bounded g ∧ GaugeFixed g) (V : Field s.M) :
    s.cross f g V =
      s.cross (evenPart f) (evenPart g) V + s.cross (evenPart f) (oddPart g) V +
        s.cross (oddPart f) g V := by
  rw [s.split_left h m.1, s.cross_comm (evenPart f) g,
    s.split_left m (valid_parts h).1.1,s.cross_comm (evenPart g),s.cross_comm (oddPart g)]

lemma odd_split (h : Bounded f ∧ GaugeFixed f) (m : Bounded g ∧ GaugeFixed g) :
    oddPart (s.cross f g) =
      (fun V => oddPart (s.cross (evenPart f) (evenPart g)) V +
        oddPart (s.cross (evenPart f) (oddPart g)) V + oddPart (s.cross (oddPart f) g) V) := by
  funext U
  simp only [oddPart,s.split_cross h m,Complex.add_im,Complex.ofReal_add,mul_add]

variable {s} {i : Fin 2}

lemma TestField.even (h : s.TestField i f b) : s.TestField i (evenPart f) b :=
  ⟨(valid_parts h.valid).1,h.pos,even_price h.rated⟩

lemma TestField.odd (h : s.TestField i f b) (hc : 0 < c)
    (y : Rated s.p (s.q i) (oddPart f) c) : s.TestField i (oddPart f) c :=
  ⟨(valid_parts h.valid).2,hc,y⟩

lemma even_real (s : PairStep k) (f : Field (Cells.fine s.l s.M) → ℂ) : s.noPhase (evenPart f) :=
  fun _ _ => rfl

#print axioms split_shift
#print axioms split_cross
#print axioms odd_split
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
