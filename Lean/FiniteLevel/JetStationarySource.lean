import JetStationaryPair
/-!
# The reference covariance on every later stationary interval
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
open PairStep
/-- A real connected field to the precision of the imaginary estimate. -/
structure RealBond {r : Rule p} {X : Locations 2} {z : ℝ} (f : Frame r X z) where
  ψ : Field f.grid → ℂ
  valid : Bounded ψ ∧ GaugeFixed ψ
  real : ∀ U, (ψ U).im = 0
  zero : ψ 1 = 0
  size : Runs p r.a f.action f.scale X 0 ψ (r.bond z f.scale)
  error : Runs p r.a f.action f.scale X 0 (fun U => f.state.ψ U - ψ U) (r.oddBond z f.scale)

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (x : Reference d.frame)

def rawPair : ReferencePair (w.step d) (r.leaf z w.β) (r.oddLeaf z w.β) where
  g := x.φ
  full := w.test d
  fixed i := ⟨x.regular i,r.leaf_pos w.hz w.start,(x.size i).here (r.threshold_floor.trans w.start)⟩
  real i U V := (x.re i U).trans (x.re i V).symm
  small i := ⟨valid_subtract (d.regular i) (x.regular i),r.oddLeaf_pos w.hz w.prev.pos,
    (x.error i).here (r.threshold_floor.trans w.start)⟩

lemma home_eq : (w.step d).home = address w.M X 0 := address_parent _ _ _ _

lemma principal_price :
    Runs p r.a w.D.output w.F X 0 (w.rawPair d x).principal (r.B*(w.step d).birthCost) := by
  have h := (w.step d).cross_bill ((w.rawPair d x).fixed 0) ((w.rawPair d x).fixed 1)
  rw [w.home_eq d] at h
  exact Carry.inject r.four (w.step d).birth_pos.le
    ((w.rawPair d x).regular.orbits _) (even_price h.1)

lemma discarded_price :
    Runs p r.a w.D.output w.F X 0
      (fun V => (w.step d).covariance V - (w.rawPair d x).principal V) (r.B*w.shadow) := by
  have a := (w.rawPair d x).bill.relax (w.shadow_bound d)
  rw [w.home_eq d] at a
  have g : GaugeFixed (fun V => (w.step d).covariance V - (w.rawPair d x).principal V) :=
    fun t U => congrArg₂ (· - ·) ((w.step d).covariance_regular.2 t U)
      ((w.rawPair d x).regular t U)
  exact Carry.inject r.four w.shadow_pos.le (g.orbits p) a

#print axioms principal_price
#print axioms discarded_price
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
