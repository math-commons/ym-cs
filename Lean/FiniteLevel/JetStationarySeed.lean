import JetStationaryCarry
/-!
# Initialization of the real connected reference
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
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {f g : Frame r X z}

namespace RealBond

def start (f : Frame r X z) (h : OddState f.state) :
    RealBond f where
  ψ := evenPart f.state.ψ
  valid := (valid_parts f.state.valid).1
  real _ := rfl
  zero := by simp [evenPart,f.state.zero]
  size := f.state.bond.even
  error := by
    refine h.two.agree 0 ?_
    intro U _
    rw [sub_zero]
    exact sub_eq_of_eq_add' (split_parts _ _).symm

def move (q : f = g) (x : RealBond f) : RealBond g := q ▸ x

def value (x : RealBond f) (u : f.Point) := x.ψ (f.atPoint u)

lemma move_value (q : f = g) (x : RealBond f) (u : g.Point) :
    (move q x).value u = x.value (Frame.move q.symm u) := by
  subst g
  rfl

lemma move_both (q : f = g) (x : RealBond f) (u : f.Point) :
    (move q x).value (Frame.move q u) = x.value u := by
  subst g
  rfl

lemma remainder (x : RealBond f) (q : r.a ≤ f.scale) (u : f.Point) :
    ‖f.bond u - x.value u‖ ≤ 2*r.oddBond z f.scale := by
  have t := center_bound (x.error.here q) u.val u.property
  rw [center] at t
  simp only [f.state.zero,x.zero,sub_zero] at t
  exact t

#print axioms start
#print axioms remainder
end RealBond
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
