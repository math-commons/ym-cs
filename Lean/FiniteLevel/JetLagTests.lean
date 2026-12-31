import JetLagRecent
import RadiusNoise
/-!
# Localized Gaussian tests for the last n increments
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

structure Partial where
  f : s.InputField
  g : Fin 2 → s.InputField
  valid : s.TestField 0 f (2*p.smallBond)
  single : ∀ i, s.TestField i (g i) (2*p.smallLeaf)

variable {p}

lemma reduce {i : Fin 2} {f g : s.InputField} {b x : ℝ}
    (u : s.TestField i f b) (w : s.TestField i g (x*b)) (e : x ≤ 1) :
    s.TestField i (fun U => f U - g U) (2*b) := by
  refine ⟨valid_subtract u.valid w.valid,mul_pos (by norm_num) u.pos,?_⟩
  rw [two_mul]
  exact (u.rated.minus w.rated).relax
    (add_le_add le_rfl (mul_le_of_le_one_left u.pos.le e))

namespace Partial
variable (d : Partial p)

structure Views where
  mean : Resolution (s.carryOne d.valid)
  right : Resolution (s.otherCarry (p.ref.fixed 0) (d.single 1))
  left : Resolution (s.otherCarry (d.single 0) (p.ref.fixed 1))

theorem views : Nonempty d.Views := by
  obtain ⟨a⟩ := (s.carryOne d.valid).has_rows
  obtain ⟨b⟩ := (s.otherCarry (p.ref.fixed 0) (d.single 1)).has_rows
  obtain ⟨c⟩ := (s.otherCarry (d.single 0) (p.ref.fixed 1)).has_rows
  exact ⟨⟨a,b,c⟩⟩

def base (x : d.Views) := x.mean.carryBase.im + x.right.directBase.im + x.left.directBase.im

#print axioms reduce
#print axioms views
end Partial
end PairStep.Split
end YMCS.Marked.XJ.Match.Compatible
end
