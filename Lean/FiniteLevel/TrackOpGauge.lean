import TrackMatrix
import TrackGauge
/-!
# Operator-valued spatial tests in the exact gauge integral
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

variable [DecidableEq J]
variable (q : Rotation _ _ ρ) (b : Continuous M) (t : ∀ x, (M x).PosSemidef)
    (l : ∀ i g, Commute (L i) (ρ g)) (r : ∀ i g, Commute (R i) (ρ g))
    (h : ∀ i, Continuous (B i)) (v : ∀ i x, Inside (M x) (B i x))
include q b t l r h v

theorem polynomial_op (p : 0 ≤ β) (j : ℕ) :
    ‖short e β j ρ (dressSteps L R B)‖ ≤ cost L R *
      ‖short e β j ρ (fun _ : Fin (n+1) => M)‖ := by
  obtain ⟨I,i,φ,u,a⟩ := bond_expansion (E:=Edge N) p j
  have w (i) : Continuous (dressSteps L R B i) :=
    (continuous_const.matrix_mul (h i)).matrix_mul continuous_const
  rw [slice_eq e β j q w,
    slice_eq e β j q (B:=fun _ : Fin (n+1) => M) (fun _ => b)]
  have d (i) : weighted β j (dressSteps L R B i) =
      dressSteps L R (fun i => weighted β j (B i)) i := by
    funext x
    simp only [weighted,dressSteps,mul_smul_comm,smul_mul_assoc]
  simp_rw [d]
  exact operators (upright N) q (rotate_continuous src dst) u (Bridge.rotate_mul _ _)
    (bond_rotate _ _ β j) a (bond_continuous β j) (sides N)
    (weighted_cont β j b) (weighted_pos p j t) l r (fun i => weighted_cont β j (h i))
    (fun i x => (v i x).scale (area_pos p j x).le)

theorem gauge_op (p : 0 ≤ β) :
    ‖sumPrior e β ρ (dressSteps L R B)‖ ≤ cost L R *
      ‖sumPrior e β ρ (fun _ : Fin (n+1) => M)‖ := by
  have w (i) : Continuous (dressSteps L R B i) :=
    (continuous_const.matrix_mul (h i)).matrix_mul continuous_const
  exact le_of_tendsto_of_tendsto (limit e p q w).norm
    ((limit e p q (B:=fun _ : Fin (n+1) => M) (fun _ => b)).norm.const_mul _)
    (Eventually.of_forall (polynomial_op e q b t l r h v p))

#print axioms polynomial_op
#print axioms gauge_op

end Track
end YMCS.Torus.WilsonLoop.Time
