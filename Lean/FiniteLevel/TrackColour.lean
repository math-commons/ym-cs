import TrackOpLines
import TrackOpen
import WeaveTests
/-!
# A contractive color map at every spatial slice, between the creation and annihilation operators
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

open Charge.Aux
variable (x : Base N) (p q : Bool) (s t : Aux.T n)

open scoped Kronecker
variable {D : Fin (n+1) → Links N → Mat Hub}

def colours (D : Fin (n+1) → Links N → Mat Hub) (i : Fin (n+1)) (X : Links N) :=
  planeWeight X ⊗ₖ D i X

lemma colours_cont (h : ∀ i, Continuous (D i)) (i) : Continuous (colours D i) :=
  continuous_matrix fun _ _ =>
    (planeCont.matrix_elem _ _).mul ((h i).matrix_elem _ _)

lemma colours_inside (v : ∀ i X, small (D i X)) (i) (X) :
    Inside (coupledWeight X) (colours D i X) :=
  (Inside.same (sheet_positive (Plane.C X) (planePSD X))).tensor (v i X).inside

def gated (D : Fin (n+1) → Links N → Mat Hub) :=
  dressSteps (before p s (openGate p x))
    (after p s t (openGate p x) (closeGate q x)) (colours D)

theorem colour_bound (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (h : ∀ i, Continuous (D i)) (v : ∀ i X, small (D i X)) :
    ‖marked e β k (coupled x) (gated x p q s t D) / Z N β ((k+1:ℕ):ℤ)‖ ≤ 12 := by
  have a (g) : Commute (openGate p x) (coupled x g) := (openGate_comm _ _ _).symm
  have z (g) : Commute (closeGate q x) (coupled x g) := (closeGate_comm _ _ _).symm
  have y : Representation e (fun U => (2 * (dirac U).det) * circuits e [x] U)
      (coupled x) coupledWeight := by
    simpa [circuits] using coupled_rep e x
  have w := normalized_op e (fun i g => start_comm p s i (a g))
    (fun i g => stop_comm p s t i (a g) (z g)) (colours_cont h) (colours_inside v) d b k [x] y
  have j : 2 * (3:ℝ)^([x].length) = 6 := by norm_num
  rw [j] at w
  exact w.trans ((mul_le_mul_of_nonneg_right (two_gates x p q s t)
    (by norm_num : (0:ℝ) ≤ 6)).trans (by norm_num))

#print axioms colours_inside
#print axioms colour_bound

end Track
end YMCS.Torus.WilsonLoop.Time
