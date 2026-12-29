import BeamRight
import LoopTimeAuxSDProfiles
/-!
# A normalized positive combination of four physical endpoint profiles on a cube
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


variable {n : ℕ}

structure Cube (n : ℕ) where
  side : ℕ+
  size : side.val = n+1
  even : EvenBox (fun _ => side)
  β : ℝ
  weak : 1 ≤ β
  copies : ℕ

abbrev Label := Bool × Bool

def Cube.pick (c : Cube n) (y : Label) : Channel n where
  box := fun _ => c.side
  even := c.even
  dates := c.size
  β := c.β
  weak := c.weak
  copies := c.copies
  site := 0
  spin := if y.2 then !y.1 else y.1
  backward := y.2

def total (f : Label → ℝ) :=
  2*(f (true,false)+f (true,true)) + 3*(f (false,false)+f (false,true))

lemma Cube.balance (c : Cube n) : total (fun y => (c.pick y).arc 0) = 4 := by
  have h := congrArg Complex.re (cube_profiles c.size c.even c.weak c.copies)
  norm_num [Complex.mul_re] at h
  have a : (0:Fin (n+1)).rev = Fin.last n := by ext; simp
  simp only [total,Channel.arc,Channel.value,Channel.sample,Cube.pick,Bool.false_eq_true,
    if_false,if_true,Bool.not_true,Bool.not_false,a]
  exact h

lemma floor (f : Label → ℝ) (h : total f = 4) : ∃ y, 2/5 ≤ f y := by
  unfold total at h
  by_contra! b
  linarith [b (true,false),b (true,true),b (false,false),b (false,true)]

#print axioms Cube.balance
#print axioms floor

end Beam
end YMCS.Torus.WilsonLoop.Time
