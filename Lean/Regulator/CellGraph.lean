import CellSU
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

open Vacuum.Forest.Coupling

namespace Bridge

variable {E S : Type}
def rotate (s t : E → S) (g : S → SU) (x : E → SU) (e : E) :=
  g (s e) * x e * (g (t e))⁻¹

lemma rotate_mul (s t : E → S) (g h : S → SU) (x : E → SU) :
    rotate s t (g*h) x = rotate s t g (rotate s t h x) := by
  funext i
  simp only [rotate,Pi.mul_apply,_root_.mul_inv_rev,mul_assoc]

lemma rotate_continuous (s t : E → S) :
    Continuous (fun p : (S → SU) × (E → SU) => rotate s t p.1 p.2) := by
  apply continuous_pi
  intro e
  unfold rotate
  fun_prop

variable [Fintype E]

def bond (β : ℝ) (n : ℕ) (x y : E → SU) : ℂ :=
  ∏ i, (plaquette β n (y i * (x i)⁻¹) : ℂ)

theorem bond_expansion {β : ℝ} (p : 0 ≤ β) (n : ℕ) :
    Expansion (bond (E := E) β n) :=
  Expansion.prod (X := E → SU) (ι := E) (f := fun i x y => (plaquette β n (y i * (x i)⁻¹) : ℂ)) univ
    (fun e => (su_plaquette p n).pull (continuous_apply e))

lemma bond_rotate (s t : E → S) (β : ℝ) (n : ℕ) (g : S → SU) (x y : E → SU) :
    bond β n (rotate s t g x) (rotate s t g y) = bond β n x y := by
  refine prod_congr rfl fun e _ => ?_
  have q : rotate s t g y e * (rotate s t g x e)⁻¹ =
      (g (s e) * (y e * (x e)⁻¹)) * (g (s e))⁻¹ := by
    simp [rotate,mul_assoc]
  rw [q]
  simp only [plaquette,shiftCost,su_cyclic (g (s e) * _) (g (s e))⁻¹,
    inv_mul_cancel_left]

lemma bond_reverse (β : ℝ) (n : ℕ) (x y : E → SU) :
    bond β n y x = conj (bond β n x y) := by
  rw [bond,bond,map_prod]
  refine prod_congr rfl fun i _ => ?_
  have h := su_inverse (y i*(x i)⁻¹)
  rw [_root_.mul_inv_rev,inv_inv] at h
  simp only [Complex.conj_ofReal,plaquette,shiftCost,h,Complex.conj_re]

end Bridge

end
end YMCS.Torus
