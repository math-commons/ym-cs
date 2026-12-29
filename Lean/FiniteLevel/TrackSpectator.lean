import TrackProduct
import WeaveAncilla
import LoopTimeAuxRealizes
/-!
# All further represented factors can be retained in the marked and unmarked integrals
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

theorem spectator (p : 0 ≤ β) (a : Representation e F ρ M) (b : Realizes e H) :
    ‖∫ U, (Torus.gauge β U : ℂ) * (full e ρ (insertions L R M f) U * H U) ∂prior N‖ ≤
    cost L R * ‖∫ U, (Torus.gauge β U : ℂ) * (F U * H U) ∂prior N‖ := by
  obtain ⟨K,c,w,σ,A,d⟩ := b
  have g := a.tensor d
  have u := gauge_bound e g.rotation g.continuous g.positive
    (L:=fun i => L i ⊗ₖ (1:Mat K)) (R:=fun i => R i ⊗ₖ (1:Mat K))
    (fun i z => larger_commute (l i z) (σ z))
    (fun i z => larger_commute (r i z) (σ z)) h v p
  rw [plain e g] at u
  simp only [sumPrior,factor e d] at u
  exact u.trans (mul_le_mul_of_nonneg_right (larger_cost L R) (norm_nonneg _))

#print axioms spectator

end Track
end YMCS.Torus.WilsonLoop.Time
