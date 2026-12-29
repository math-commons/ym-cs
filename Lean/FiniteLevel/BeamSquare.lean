import BeamBound
/-!
# A uniform first-difference bound from the finite second differences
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

lemma Tables.square {f : ℕ → ℝ} (g : Tables n f) (r : ℝ) (w : (j+2)*d ≤ n) :
    r*(f ((j+1)*d) - r*f (j*d)) ≤ f ((j+2)*d)-r*f ((j+1)*d) := by
  obtain ⟨W,c,l,y⟩ := g
  have v (i : ℕ) (a : i ≤ j+2) := y (i*d) ((Nat.mul_le_mul_right d a).trans w)
  refine le_of_tendsto_of_tendsto
    (((v (j+1) (by omega)).sub ((v j (by omega)).const_mul r)).const_mul r)
    ((v _ le_rfl).sub ((v (j+1) (by omega)).const_mul r)) (Eventually.of_forall fun i => ?_)
  have h := mul_le_mul_of_nonneg_left ((W i).ratio r w) l
  simp only [slope,show j+1+1=j+2 from rfl] at h
  linarith only [h]

lemma Cube.square (c : Cube n) (r : ℝ) (w : (j+2)*d ≤ n) :
    r*(c.reading ((j+1)*d) - r*c.reading (j*d)) ≤
      c.reading ((j+2)*d)-r*c.reading ((j+1)*d) := by
  unfold reading
  linarith only [(c.pick (true,false)).tables.square r w,
    (c.pick (false,false)).tables.square r w]

theorem Cube.difference (c : Cube n) (w : (j+2)*d ≤ n) {x : ℝ} (p : 0 < x)
    (h : Beam.bend c.reading d j ≤ 120*x^2) :
    |c.reading (j*d)-c.reading ((j+1)*d)| ≤ 90*x := by
  have a : c.reading (j*d) ≤ 60 := by
    unfold reading Channel.curve
    linarith [(c.pick (true,false)).arc_upper (slot n (j*d)),
      (c.pick (false,false)).arc_upper (slot n (j*d))]
  have b := mul_le_mul_of_nonneg_left a (sq_nonneg x)
  unfold Beam.bend at h
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [b,h,c.square (1+x) w]
  apply le_of_mul_le_mul_left _ p
  linarith only [b,h,c.square (1-x) w]

#print axioms Tables.square
#print axioms Cube.difference

end Beam
end YMCS.Torus.WilsonLoop.Time
