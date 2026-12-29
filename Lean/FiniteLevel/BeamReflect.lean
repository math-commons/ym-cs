import BeamCommon
/-!
# Read the same positive spectral table from the other endpoint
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


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

def Table.flip (D : Table n) : Table n :=
  ⟨D.label,D.finite,D.c,D.v,D.u,D.pos,D.right,D.left⟩

lemma Table.reverse (D : Table n) (t : Aux.T n) :
    D.flip.sum t.val = D.sum t.rev.val := by
  have r : t.rev.val = n - t.val := by rw [Fin.val_rev]; omega
  simp only [Table.sum,flip,r,Nat.sub_sub_self (Nat.le_of_lt_succ t.isLt)]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma Approximated.flipped {p : Bool} {C : Aux.T n → ℂ} (m : Approximated p C)
    {z : ℂ} (r : 0 < z) (b : 0 < a) :
    ∃ μ, Fits a (fun t : Aux.T n => (C t.rev / z).re) μ := by
  obtain ⟨W,h,y⟩ := m
  choose D e using fun i => (h i).table
  let c := z.re⁻¹
  have d := Complex.pos_iff.mp r
  have l : 0 ≤ c := inv_nonneg.mpr d.1.le
  refine closure (l:=(atTop : Filter ℕ)) b (fun i => (D i).flip.fits b l) ?_
  intro t
  have f : z = (z.re:ℂ) := Complex.ext rfl d.2.symm
  have u : Tendsto (fun i => (W i t.rev / z).re) atTop (𝓝 (C t.rev / z).re) :=
    (Complex.continuous_re.tendsto _).comp ((y t.rev).div_const z)
  refine u.congr fun i => ?_
  rw [e i t.rev,Table.reverse]
  conv_lhs => rw [f]
  rw [Complex.div_ofReal_re,Complex.ofReal_re,div_eq_inv_mul]

#print axioms Table.reverse
#print axioms Approximated.flipped

end Beam
end YMCS.Torus.WilsonLoop.Time
