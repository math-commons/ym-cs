import BeamCriterion
/-!
# A single ratio inequality for the forward spin pair on a cube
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

variable {n m d j : ℕ} {r K : ℝ}

def Cube.reading (c : Cube n) (j : ℕ) :=
  2*(c.pick (true,false)).curve j + 3*(c.pick (false,false)).curve j

lemma Cube.bend (c : Cube n) (d j : ℕ) :
    Beam.bend c.reading d j =
      2*Beam.bend (c.pick (true,false)).curve d j + 3*Beam.bend (c.pick (false,false)).curve d j := by
  unfold Beam.bend reading
  ring

lemma Cube.slope (c : Cube n) (r : ℝ) (w : (j+4)*d ≤ n) :
    r*Beam.slope (Beam.bend c.reading d) r j ≤
      Beam.slope (Beam.bend c.reading d) r (j+1) := by
  have u := (c.pick (true,false)).tables.ratio r w
  have v := (c.pick (false,false)).tables.ratio r w
  simp only [Beam.slope,c.bend] at *
  linarith

theorem Cube.propagate (c : Cube n) (q : 0 < r) (w : (m+3)*d ≤ n)
    (b : Beam.bend c.reading d (m+1) ≤ r*Beam.bend c.reading d m)
    (j : ℕ) (l : j ≤ m) : Beam.bend c.reading d j ≤ 120*r^j := by
  have e : ∀ i ≤ m, Beam.slope (Beam.bend c.reading d) r i ≤ 0 :=
    Beam.propagate q (sub_nonpos.mpr b) (fun i p => c.slope r
      ((Nat.mul_le_mul_right _ (by omega : i+4 ≤ m+3)).trans w))
  induction j with
  | zero =>
    rw [pow_zero,mul_one,c.bend]
    linarith [(c.pick (true,false)).bend_start d,(c.pick (false,false)).bend_start d]
  | succ j ih =>
    calc
      _ ≤ r*Beam.bend c.reading d j := sub_nonpos.mp (e j (by omega))
      _ ≤ r*(120*r^j) := mul_le_mul_of_nonneg_left (ih (by omega)) q.le
      _ = _ := by rw [pow_succ]; ring

#print axioms Cube.bend
#print axioms Cube.propagate

end Beam
end YMCS.Torus.WilsonLoop.Time
