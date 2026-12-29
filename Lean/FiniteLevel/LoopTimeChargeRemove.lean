import LoopTimeChargeProject
/-!
# A guaranteed trivial component of a conjugated coefficient pair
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {f : G → ℂ}

def coincident (f : G → ℂ) (h g : G) := f g * conj (f (h*g*h⁻¹))
def constantPiece (f : G → ℂ) (d : ℕ) (h : G) := f h * conj (f h) / d

lemma Rated.remove (p : Rated f d) (v : 0 < d) (h : G) :
    PositiveType (fun g => coincident f h g - constantPiece f d h) := by
  obtain ⟨R,r,u,k,t,y⟩ := p
  let A (a : G) (i : R × R) := u i.1 a * conj (u i.2 (h*a))
  have e (a : G) : ∑ i, A a (i,i) = conj (f h) := by
    conv_rhs => rw [← mul_inv_cancel_right h a,y,map_sum]
    simp [A]
  refine ⟨R × R,inferInstance,fun i a => traceless (A a) (conj (f h)/d) i,?_,?_⟩
  · intro i
    unfold traceless A
    exact ((t i.1).mul (Complex.continuous_conj.comp ((t i.2).comp
      (continuous_const.mul continuous_id)))).sub continuous_const
  intro a b
  dsimp only
  rw [project _ _ _ _ (e a) (e b) d k v,starRingEnd_self_apply,coincident,constantPiece]
  congr 1
  rw [show h*(b*a⁻¹)*h⁻¹ = (h*b)*(h*a)⁻¹ by simp [_root_.mul_inv_rev,mul_assoc],
    y,y,map_sum,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [A,map_mul,starRingEnd_self_apply]
  ring

end Charge

#print axioms Charge.Rated.remove

end YMCS.Torus.WilsonLoop.Time
