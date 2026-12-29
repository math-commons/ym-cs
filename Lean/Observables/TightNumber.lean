import TightSigned
import FusionFreeLimit

/-!
# The excess doubling cost is at most twice the square root of the pressure defect times the count
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ} {X Y : ℝ}



lemma correction {x y z : ℝ} (a : 0 < x) (b : 0 < y) (c : 0 < z) :
    Tight.cost x y z / y ≤ 1 + 2 * √(x*x/y * |x*y/z^2-1|) := by
  have d : x*y-z^2 ≤ x*y * |x*y/z^2-1| := by
    by_cases h : 0 ≤ x*y-z^2
    · have i : 0 ≤ x*y/z^2-1 := sub_nonneg.mpr
        ((one_le_div (sq_pos_of_pos c)).mpr (sub_nonneg.mp h))
      exact (le_abs_self _).trans (Padding.swap_number c i)
    exact (le_of_not_ge h).trans (by positivity)
  rw [Tight.cost,add_div,div_self b.ne',mul_div_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ b]
  have w : 0 ≤ x*x/y * |x*y/z^2-1| := by positivity
  conv => rhs; rhs; rw [← Real.sqrt_sq b.le]
  rw [← Real.sqrt_mul w]
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_left d a.le).trans_eq
  field_simp

lemma toll_correction (v : 0 ≤ β) (a b l r t : ℕ) :
    Tight.cost (mass β l a b r r) (mass β l a b t t) (mass β l a b r t) /
        mass β l a b t t ≤ 1 + 2 * √(Padding.factor β l a b r r t *
          |LengthChange.price β l a b r t|) :=
  correction (mass_pos v _ _ _ _) (mass_pos v _ _ _ _) (strict_trace _ v _).2

#print axioms correction
#print axioms toll_correction

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
