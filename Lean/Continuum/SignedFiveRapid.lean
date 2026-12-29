import SignedFiveCombinatorial
/-! A uniform all-orders estimate over the full fixed-period filter, restricted to aligned lattices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

def Rapid (l : ℕ+) (τ : ℝ) (k : ℤ) (L : Period) (n : ℕ) (H : ℝ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
    ∀ M : Shape, q.sides = Cells.fine l M →
      ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)),
        (∀ i, ‖d i‖ ≤ beta 1 q.a) →
          ‖tallyAt l τ k q d a z (fun V =>
            H (failures (MarkFlow.radius (cooling l q)) V))‖ ≤ C*q.a^(j+1)

theorem signed_moments (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n : ℕ) (b : 0 < m) :
    Rapid l τ k L n (fun N => N^m) := by
  obtain ⟨C,c,t⟩ := outgoing_size L l
  refine ⟨C^m*8^n,by positivity,fun j => ?_⟩
  filter_upwards [t,batch_rate k h l p n b (j+3*m+4*n),wide_eventually h]
    with q y v r M e d a z u
  rw [e] at r
  exact (v M e).moment b r d a z u p (y M e)

end YMCS.Marked.Shell.LocalPhase
end
