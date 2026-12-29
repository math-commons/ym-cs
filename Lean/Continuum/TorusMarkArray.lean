import TorusMarkProduct
import TorusMarkTrim
/-! One test function covers reference subtraction and intrinsic centering. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}

def array (a : ℝ) (k : ℤ) (p : Fin n → Label)
    (x : Fin n → Site N) (y : Fin n → Site M) (U : Field N) :=
  ∏ i, ((Y (beta 1 a) U (x i) (p i) - target (beta 1 a) k (p i) (y i))/(a:ℂ)^3)

lemma array_cont (a : ℝ) (k : ℤ) (p : Fin n → Label)
    (x : Fin n → Site N) (y : Fin n → Site M) :
    Continuous (array a k p x y) :=
  continuous_finsetProd _ fun i _ =>
    ((Y_continuous _ (x i) (p i)).sub continuous_const).div_const _

lemma array_bound (h : 0 < a) (k : ℤ) (t : Tall 4 M) (p : Fin n → Label)
    (x : Fin n → Site N) (y : Fin n → Site M) (U : Field N) :
    ‖array a k p x y U‖ ≤ (beta 1 a)^(4*n) := by
  refine (product_bound h one_pos k t p x y U).trans ?_
  rw [div_one,beta,mul_one,div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

def singleArray (k : ℤ) (r : Mesh 1) :=
  array r.a k (fun _ : Fin 1 => diag 0) (fun _ => (0 : Site r.sides))
    (fun _ => (0 : Site (cube r.ref)))

theorem array_first (k : ℤ) (r : Mesh 1) :
    expectation (beta 1 r.a) k (singleArray k r) = (firstReal k r : ℂ) := by
  have h : singleArray k r =
      Q r.a (beta 1 r.a) k r.ref (diag 0) (0 : Site r.sides) := by
    funext U
    simp only [singleArray,array,Fintype.prod_unique]
    rfl
  rw [first_real,h]
  exact single_eq _ _ _ _ (grid_nz k r)

theorem array_local (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    expectation (beta 1 o.grid.a) k (array o.grid.a k p o.node o.node) = localRead k p o := rfl

end YMCS.Marked.Stencil
end
