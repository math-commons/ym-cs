import BeamSpectrum
import BeamPoly
/-!
# A common nonnegative spectral table on the whole discrete interval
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

variable {n : ℕ} {p : Bool} {C : Aux.T n → ℂ}

structure Table (n : ℕ) where
  label : Type
  finite : Fintype label
  c : label → ℝ
  u : label → ℝ
  v : label → ℝ
  pos : ∀ i, 0 ≤ c i
  left : ∀ i, 0 ≤ u i
  right : ∀ i, 0 ≤ v i

attribute [instance] Table.finite

def Table.sum (D : Table n) (r : ℕ) :=
  ∑ i, D.c i * D.u i ^ r * D.v i ^ (n-r)

lemma adjust (p : Bool) (t : Aux.T n) (w u v : ℝ) :
    w * u ^ delay p t * v ^ (n+1-delay p t) =
    w * (if p then u else v) * u ^ t.val * v ^ (n-t.val) := by
  have e : n+1-t.val = n-t.val+1 := by have := t.isLt; omega
  cases p
  · simp only [delay,Bool.false_eq_true,if_false,e,pow_succ]
    ring
  · simp only [delay,if_true,Nat.add_sub_add_right,pow_succ]
    ring

theorem Series.table (a : Series p C) :
    ∃ D : Table n, ∀ t, C t = (D.sum t.val : ℂ) := by
  obtain ⟨I,f,d,A,V,q,h⟩ := a
  obtain ⟨w,U,b,l⟩ := eigen V q
  let D : Table n :=
    ⟨I × I,inferInstance,fun i => ‖U i.1 i.2‖^2 * if p then w i.1 else w i.2,
      fun i => w i.1,fun i => w i.2,
      fun i => mul_nonneg (sq_nonneg _) (by split <;> apply b),
      fun _ => b _,fun _ => b _⟩
  refine ⟨D,fun t => ?_⟩
  rw [h t,l]
  simp only [D,Table.sum,Fintype.sum_prod_type,Complex.ofReal_sum,adjust]

#print axioms adjust
#print axioms Series.table

end Beam
end YMCS.Torus.WilsonLoop.Time
