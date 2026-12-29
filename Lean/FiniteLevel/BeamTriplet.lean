import BeamLate
/-!
# Three late measurements bound every earlier second difference of the charged arc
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

def Channel.curve (C : Channel n) (j : ℕ) := C.arc (slot n j)

theorem tables {p : Bool} {C : Aux.T n → ℂ} (a : Approximated p C)
    {z : ℂ} (h : 0 < z) (b : Bool) :
    Tables n (fun j => (C (if b then (slot n j).rev else slot n j) / z).re) := by
  obtain ⟨W,g,y⟩ := a
  choose D e using fun i => (g i).table
  have s := Complex.pos_iff.mp h
  refine ⟨fun i => if b then (D i).flip else D i, z.re⁻¹,
    inv_nonneg.mpr s.1.le,fun j u => ?_⟩
  let t := if b then (slot n j).rev else slot n j
  have v : Tendsto (fun i => (W i t / z).re) atTop (𝓝 (C t / z).re) :=
    (Complex.continuous_re.tendsto _).comp ((y t).div_const z)
  refine v.congr fun i => ?_
  have f : z = (z.re:ℂ) := Complex.ext rfl s.2.symm
  rw [e]
  conv_lhs => rw [f]
  rw [Complex.div_ofReal_re,div_eq_inv_mul]
  have r : (slot n j).val = j := min_eq_right u
  cases b
  · simp [t,r]
  simp only [t,if_true,← Table.reverse,r,Complex.ofReal_re]

theorem Channel.tables (C : Channel n) : Tables n C.curve := by
  have z := real_norm C.even C.weak (C.copies+1)
  have y := zero_le_one.trans C.weak
  unfold curve arc value sample
  by_cases h : C.backward = true
  · simp only [h,if_true]
    exact Beam.tables (reverseModel C.dates C.spin C.site y _) z true
  simp only [if_neg h]
  exact Beam.tables (modeled C.dates C.spin C.site y _) z false

lemma Channel.bend_start (C : Channel n) (d : ℕ) : bend C.curve d 0 ≤ 24 := by
  have y (j) : 0 ≤ C.curve j :=
    (Complex.nonneg_iff.mp (C.signs (if C.backward then (slot n j).rev else slot n j)).1).1
  unfold curve at y
  unfold bend curve
  linarith [C.arc_upper (slot n (0*d)),C.arc_upper (slot n ((0+2)*d)),y ((0+1)*d)]

theorem Channel.triplet (C : Channel n) (q : 0 < r) (w : j ≤ m)
    (h : (m+2)*d ≤ n) (g : bend C.curve d m ≤ K*r^m) :
    bend C.curve d j ≤ (24+K)*r^j := by
  apply le_of_mul_le_mul_left _ (pow_pos q (m-j))
  calc
    _ ≤ _ := C.tables.split q.le w h
    _ ≤ r^m*24+K*r^m := add_le_add (mul_le_mul_of_nonneg_left
      (C.bend_start d) (pow_nonneg q.le _)) g
    _ = _ := by
      rw [mul_left_comm (r^(m-j)),← pow_add,Nat.sub_add_cancel w]
      ring

#print axioms Channel.tables
#print axioms Channel.triplet

end Beam
end YMCS.Torus.WilsonLoop.Time
