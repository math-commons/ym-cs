import TrackIntegrate
import LoopTimeAuxRepresentation
/-!
# Arbitrary time-dependent spin factors in the original gauge integral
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

def paths (ρ : Line N → Mat J) (B : Fin (n+1) → Links N → Mat J) (a : Ribbon N n) :=
  trace (Bridge.product (fun i => ρ (a.2 i)⁻¹ * B i (a.1 i)))

def full (ρ : Line N → Mat J) (B : Fin (n+1) → Links N → Mat J) (U : Field N) :=
  paths ρ B (slices e U)

def sumPrior (β : ℝ) (ρ : Line N → Mat J) (B : Fin (n+1) → Links N → Mat J) :=
  ∫ U, (Torus.gauge β U : ℂ) * full e ρ B U ∂prior N

def short (β : ℝ) (j : ℕ) (ρ : Line N → Mat J) (B : Fin (n+1) → Links N → Mat J) :=
  ∫ U, (polynomial β j U : ℂ) * full e ρ B U ∂prior N

lemma paths_cont (q : Rotation _ _ ρ) (b : ∀ i, Continuous (B i)) : Continuous (paths ρ B) := by
  unfold paths
  simp only [reverse_eq]
  have r := continuous_matrix q.smooth
  apply Continuous.matrix_trace
  exact rprod_cont.comp (f:=fun a : Ribbon N n => fun i =>
    ρ (a.2 i)⁻¹ * B i (a.1 i)) (continuous_pi fun i =>
      (r.comp (by fun_prop)).matrix_mul ((b i).comp (by fun_prop)))

lemma full_cont (q : Rotation _ _ ρ) (b : ∀ i, Continuous (B i)) : Continuous (full e ρ B) :=
  (paths_cont q b).comp (slices_cont e)

#print axioms paths_cont
#print axioms full_cont

end Track
end YMCS.Torus.WilsonLoop.Time
