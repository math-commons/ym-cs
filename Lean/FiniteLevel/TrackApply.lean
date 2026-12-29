import TrackColour
/-!
# Move the auxiliary color function into the ordered trace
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

def jointRead (D : Fin (n+1) → Links N → Mat Hub) (U : Field N) :=
  readOp (fun i => coupled x (line e U i)⁻¹)
    (fun i => colours D i (Plane.links e U i)) p s t (openGate p x) (closeGate q x)

lemma joint_eq : jointRead e x p q s t D = full e (coupled x) (gated x p q s t D) := by
  funext U
  rw [jointRead,read_rotate]
  rfl

lemma pull_spatial (D : Fin (n+1) → Links N → Mat Hub)
    (f : Fin (n+1) → Links N → ℂ) (U : Field N) :
    jointRead e x p q s t (fun i X => f i X • D i X) U =
      Watch.spatial e f U * jointRead e x p q s t D U := by
  have a (i) (X) : colours (fun i X => f i X • D i X) i X =
      f i X • colours D i X := by
    ext l r
    simp only [colours,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
  rw [joint_eq,joint_eq]
  simp only [full,gated,paths,dressSteps,slices,a,mul_smul_comm,smul_mul_assoc,
    product_smul,trace_smul,smul_eq_mul,Watch.spatial]

theorem with_tests (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (h : ∀ i, Continuous (D i)) (v : ∀ i X, small (D i X))
    (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1) :
    ‖lineMean e β k f (jointRead e x p q s t D)‖ ≤ 12 := by
  have y := colour_bound e x p q s t d b k (D:=fun i X => f i X • D i X)
    (fun i => (a i).smul (h i)) (fun i X => (v i X).scale (u i X))
  simp only [marked,← joint_eq,pull_spatial] at y
  exact y

#print axioms joint_eq
#print axioms pull_spatial
#print axioms with_tests

end Track
end YMCS.Torus.WilsonLoop.Time
