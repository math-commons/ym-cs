import TrackCircuits
import LoopTimeChargeNormalize
/-!
# Normalization by the true partition function at level one higher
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
open scoped Kronecker
variable {σ : Line N → Mat I} {A : Links N → Mat I}
    {F H : Field N → ℂ}

variable [DecidableEq J]
variable (l : ∀ i g, Commute (L i) (ρ g)) (r : ∀ i g, Commute (R i) (ρ g))
    (h : ∀ i, Continuous (f i)) (v : ∀ i x, ‖f i x‖ ≤ 1)
include l r h v

theorem normalized (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (W : List (Base N))
    (a : Representation e (fun U => (2 * (dirac U).det) * circuits e W U) ρ M) :
    ‖marked e β k ρ (insertions L R M f) / Z N β ((k+1:ℕ):ℤ)‖ ≤
      cost L R * (2 * 3^W.length) := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (real_norm d p (k+1)).ne'),mul_assoc]
  exact charged e l r h v d (zero_le_one.trans p) k W a

#print axioms normalized

end Track
end YMCS.Torus.WilsonLoop.Time
