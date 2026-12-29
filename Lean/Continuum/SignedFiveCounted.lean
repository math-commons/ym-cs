import SignedFiveFaceRate
/-! Sum the moduli over the full lattice without any loss of algebraic order. -/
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

def faceReading (l : ℕ+) (τ : ℝ) (k : ℤ) (q : Mesh 1) (a : Label) (e : Site M × Axis) :=
  outgoing (beta 1 q.a) k (cooling l q/τ)
    (Forest.badFace (MarkFlow.radius (cooling l q)) e)
    (Q q.a (beta 1 q.a) k q.ref a (Cells.start l e.1))

theorem counted (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ M : Shape, q.sides = Cells.fine l M →
        ∀ a : Site M × Axis → Label,
          ∑ e, ‖faceReading l τ k q (a e) e‖ ≤ C*q.a^(j+1) := by
  obtain ⟨D,d,g⟩ := outgoing_size L l
  refine ⟨D*24,by positivity,fun j => ?_⟩
  filter_upwards [g,face_rate k h l p (j+3)] with q v w M e a
  refine (sum_le_sum fun y _ => w M e y.1 y.2 (a y)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show j+3+1=j+1+3 by omega,pow_add _ (j+1)]
  have t := q.pos
  linarith only [mul_le_mul_of_nonneg_right (v M e) (pow_pos t (j+1)).le]

end YMCS.Marked.Shell.LocalPhase
end
