import TrackSpectator
import LoopTimeAuxUncut
/-!
# Normalized bounds for insertions in a charged, padded Wilson determinant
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

def marked (e : (N 2).val = n+1) (β : ℝ) (k : ℕ) (ρ : Line N → Mat J)
    (B : Fin (n+1) → Links N → Mat J) :=
  ∫ U, (Torus.gauge β U:ℂ) * (full e ρ B U * (dirac U).det^k) ∂prior N

theorem charged (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) (W : List (Base N))
    (a : Representation e (fun U => (2 * (dirac U).det) * circuits e W U) ρ M) :
    ‖marked e β k ρ (insertions L R M f)‖ ≤
      cost L R * (2 * 3^W.length * ‖Z N β ((k+1:ℕ):ℤ)‖) := by
  have y : Realizes e (fun U => (dirac U).det^k) := by
    simpa only [circuits,List.map_nil,List.prod_nil,mul_one] using realizes_charged e k []
  have g := spectator e l r h v p a y
  have w (U : Field N) :
      (2 * (dirac U).det * circuits e W U) * (dirac U).det^k = uncut e k W U := by
    rw [uncut]
    ring
  simp_rw [w] at g
  exact g.trans (mul_le_mul_of_nonneg_left (uncut_bound e d β k W) (cost_nonnegative L R))

#print axioms charged

end Track
end YMCS.Torus.WilsonLoop.Time
