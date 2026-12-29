import TrackNormalized
import TrackOpTensor
/-!
# Any number of charged lines with matrix insertions on every date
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
    (h : ∀ i, Continuous (B i)) (v : ∀ i x, Inside (M x) (B i x))
include l r h v
theorem charged_op (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) (W : List (Base N))
    (a : Representation e (fun U => (2 * (dirac U).det) * circuits e W U) ρ M) :
    ‖marked e β k ρ (dressSteps L R B)‖ ≤
      cost L R * (2 * 3^W.length * ‖Z N β ((k+1:ℕ):ℤ)‖) := by
  have y : Realizes e (fun U => (dirac U).det^k) := by
    simpa only [circuits,List.map_nil,List.prod_nil,mul_one] using realizes_charged e k []
  have g := spectator_op e l r h v p a y
  have w (U : Field N) :
      (2 * (dirac U).det * circuits e W U) * (dirac U).det^k = uncut e k W U := by
    rw [uncut]
    ring
  simp_rw [w] at g
  exact g.trans (mul_le_mul_of_nonneg_left (uncut_bound e d β k W) (cost_nonnegative L R))

theorem normalized_op (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) (W : List (Base N))
    (a : Representation e (fun U => (2 * (dirac U).det) * circuits e W U) ρ M) :
    ‖marked e β k ρ (dressSteps L R B) / Z N β ((k+1:ℕ):ℤ)‖ ≤
      cost L R * (2 * 3^W.length) := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (real_norm d p (k+1)).ne'),mul_assoc]
  exact charged_op e l r h v d (zero_le_one.trans p) k W a

#print axioms charged_op
#print axioms normalized_op

end Track
end YMCS.Torus.WilsonLoop.Time
