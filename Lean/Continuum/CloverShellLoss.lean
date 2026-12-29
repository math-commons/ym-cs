import CloverShellMass
import CloverShellCondition
/-! The signed projection error is a covariance of two increments with no exterior constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

def lossCost (S T : Set (Site N)) (β : ℝ) (k : ℤ) (f h : Field N → ℂ) :=
  (massAt T β k - massAt (S ∪ T) β k) * (power β f - power β h)

theorem loss_identity (p : 0 ≤ β) (k : ℤ) (c : Projects S β f h)
    (a : Detached T f) (b : Detached T h) :
    expectation β k f - expectation β k h =
      expectation β 0 (fun U =>
        (marginal T β k U - marginal (S ∪ T) β k U) * (f U-h U)) := by
  let d := fun U => f U - h U
  have i : Continuous d := c.src.sub c.dst
  have j : Detached T d := detached_sub a b
  have v : Detached S (marginal (S ∪ T) β k) :=
    nested Set.subset_union_left (relax_fixed _ _ _)
  have z := against_residual c (marginal_cont _ _ _) v
  rw [← avg_sub c.src c.dst,signed_test p k i j]
  conv_rhs =>
    arg 3
    ext U
    rw [sub_mul]
  rw [avg_sub (f:=fun U => marginal T β k U*d U)
    (h:=fun U => marginal (S ∪ T) β k U*d U)
    ((marginal_cont _ _ _).mul i) ((marginal_cont _ _ _).mul i)]
  change _ = _ - expectation β 0 (fun U => marginal (S ∪ T) β k U * (f U - h U))
  rw [z,sub_zero]

theorem loss_bound (p : 0 ≤ β) (k : ℤ) (c : Projects S β f h)
    (a : Detached T f) (b : Detached T h) :
    ‖expectation β k f - expectation β k h‖^2 ≤ lossCost S T β k f h := by
  rw [loss_identity p k c a b,lossCost,← mass_loss Set.subset_union_right p,
    ← projection_power c p]
  exact schwarz β (f:=fun U => marginal T β k U - marginal (S ∪ T) β k U)
    (h:=fun U => f U-h U) ((marginal_cont _ _ _).sub (marginal_cont _ _ _))
    (c.src.sub c.dst)

end YMCS.Marked.Shell
end
