import TrackShort
import TrackLimit
import TrackBound
/-!
# Sharp domination in the unregularized gauge integral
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
    (h : ∀ i, Continuous (f i)) (v : ∀ i x, ‖f i x‖ ≤ 1)
include q b t l r h v

theorem polynomial_bound (p : 0 ≤ β) (j : ℕ) :
    ‖short e β j ρ (insertions L R M f)‖ ≤ cost L R *
      ‖short e β j ρ (fun _ : Fin (n+1) => M)‖ := by
  obtain ⟨I,i,φ,u,a⟩ := bond_expansion (E:=Edge N) p j
  have w (i) : Continuous (insertions L R M f i) :=
    (h i).smul ((continuous_const.matrix_mul b).matrix_mul continuous_const)
  rw [slice_eq e β j q w,
    slice_eq e β j q (B:=fun _ : Fin (n+1) => M) (fun _ => b)]
  have d (i) : weighted β j (insertions L R M f i) =
      insertions L R (weighted β j M) f i := by
    funext x
    simp only [weighted,insertions,mul_smul_comm,smul_mul_assoc,smul_comm (f i x)]
  simp_rw [d]
  exact bound (upright N) q (rotate_continuous src dst) u (Bridge.rotate_mul _ _)
    (bond_rotate _ _ β j) a (bond_continuous β j) (sides N)
    (weighted_cont β j b) (weighted_pos p j t) l r h v

theorem gauge_bound (p : 0 ≤ β) :
    ‖sumPrior e β ρ (insertions L R M f)‖ ≤ cost L R *
      ‖sumPrior e β ρ (fun _ : Fin (n+1) => M)‖ := by
  have w (i) : Continuous (insertions L R M f i) :=
    (h i).smul ((continuous_const.matrix_mul b).matrix_mul continuous_const)
  exact le_of_tendsto_of_tendsto (limit e p q w).norm
    ((limit e p q (B:=fun _ : Fin (n+1) => M) (fun _ => b)).norm.const_mul _)
    (Eventually.of_forall (polynomial_bound e q b t l r h v p))

#print axioms polynomial_bound
#print axioms gauge_bound

end Track
end YMCS.Torus.WilsonLoop.Time
