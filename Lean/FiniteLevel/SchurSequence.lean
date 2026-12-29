import SchurTerminal
/-!
# Recursive Gaussian reconstruction along genuine solved block data
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}

/-- The nonlinear solved branch and its own whitened Hessian at every step.
    The terminal energy may be semidefinite. -/
inductive Route : (M : Shape) → ℝ → Schur.Cov M → Type where
  | finish {M : Shape} {β : ℝ} {C : Schur.Cov M} (h : Schur.History M β C) :
      Route M β C
  | move {M : Shape} {l : ℕ+} {β τ : ℝ} {C : Schur.Cov (fine l M)}
      {A : YMCS.Torus.Field (fine l M) → ℝ}
      (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
      (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
      (next : Route M (β/l.val) (Schur.step l M τ C)) :
      Route (fine l M) β C

structure NoiseMap (M : Shape) (β : ℝ) (C : Schur.Cov M) where
  space : Type
  [group : NormedAddCommGroup space]
  [inner : InnerProductSpace ℝ space]
  [finite : FiniteDimensional ℝ space]
  map : space →L[ℝ] Fields M
  exactness : Ladder (metric β C) map

attribute [instance] NoiseMap.group NoiseMap.inner NoiseMap.finite

namespace Route

variable {C : Schur.Cov M}

def reconstruct : {M : Shape} → {β : ℝ} → {C : Schur.Cov M} → Route M β C → NoiseMap M β C
  | _, b, D, .finish h =>
    { space := Terminal b D
      map := terminal b D
      exactness := end_solved h }
  | _, _, _, @Route.move N n _ _ _ _ B old ht W next =>
    let s := reconstruct next
    { space := WithLp 2 (s.space × Space2 n N)
      map := combine B W s.map
      exactness := extend B old ht W s.map s.exactness }

theorem history (r : Route M β C) : Schur.History M β C := by
  cases r with
  | finish h => exact h
  | move _ old _ _ _ => exact solved_history old

theorem coupling (r : Route M β C) : 0 < β := (Schur.history r.history).1

theorem readout (r : Route M β C) : Readout (metric β C) r.reconstruct.map :=
  r.reconstruct.exactness.readout

end Route

#print axioms Route.reconstruct
#print axioms Route.history
#print axioms Route.coupling
#print axioms Route.readout

end YMCS.Curvature.Block
