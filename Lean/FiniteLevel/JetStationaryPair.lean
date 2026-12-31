import JetStationaryLinearity
/-!
# The covariance of the real stationary marks and its error on the full chart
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

structure ReferencePair (s : PairStep k) (b c : ℝ) where
  g : Fin 2 → Field (Cells.fine s.l s.M) → ℂ
  full : ∀ i, s.TestField i (s.φ i) b
  fixed : ∀ i, s.TestField i (g i) b
  real : ∀ i, s.noPhase (g i)
  small : ∀ i, s.TestField i (fun U => s.φ i U - g i U) c

namespace ReferencePair
variable (u : ReferencePair s b c)
def δ (i : Fin 2) (U : Field (Cells.fine s.l s.M)) := s.φ i U - u.g i U

def principal := evenPart (s.cross (u.g 0) (u.g 1))

lemma add (i : Fin 2) : (fun U => u.g i U + u.δ i U) = s.φ i :=
  funext fun _ => add_sub_cancel _ _

lemma regular : GaugeFixed u.principal := by
  let q := s.other (u.fixed 0) (u.fixed 1)
  have h : GaugeFixed q.covariance := q.covariance_regular.2
  rw [q.cross_eq] at h
  exact fun g V => congrArg (fun z : ℂ => (z.re:ℂ)) (h g V)

lemma identity (V : Field s.M) :
    s.covariance V =
      s.cross (u.g 0) (u.g 1) V + s.cross (u.g 0) (u.δ 1) V + s.cross (u.δ 0) (s.φ 1) V := by
  have f (i) : Bounded (u.δ i) := (u.small i).valid.1
  rw [s.cross_eq,← u.add 0,s.cross_add V (u.fixed 0).valid.1 (f 0) (u.full 1).valid.1,
    ← s.cross_add_right V (u.fixed 1).valid.1 (f 1) (u.fixed 0).valid.1,u.add 1]

theorem bill :
    Rated s.p s.home (fun V => s.covariance V - u.principal V) (s.shadowCost b c) := by
  have a := (s.real_bill (u.fixed 0) (u.fixed 1) (u.real 0) (u.real 1)).1
  have x := (s.cross_bill (u.fixed 0) (u.small 1)).1
  have y := (s.cross_bill (u.small 0) (u.full 1)).1
  have eq : (fun V => s.covariance V - u.principal V) =
      (fun V => oddPart (s.cross (u.g 0) (u.g 1)) V +
        s.cross (u.g 0) (u.δ 1) V + s.cross (u.δ 0) (s.φ 1) V) := by
    funext V
    rw [u.identity,principal]
    linear_combination -(split_parts (s.cross (u.g 0) (u.g 1)) V)
  rw [eq]
  exact ((a.add x).add y).relax (le_of_eq (by unfold shadowCost; ring))

#print axioms regular
#print axioms bill
end ReferencePair
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
