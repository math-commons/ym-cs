import SignedFiveSupport
/-! Only weighted configurations with many failures remain after finite subtraction. -/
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

theorem tally_identity (d : ℕ) (b : 0 ≤ t) {T : Field M → ℂ} (h : Integrable T (prior M)) :
    tally T (Forest.exterior M t).w - tally T (unresolved d t) =
      tally T (fun V => correction d (failures t V)) := by
  have e (V : Field M) :
      unresolved d t V = (Forest.exterior M t).w V - correction d (failures t V) := by
    rw [← off_union d b V,sub_sub_cancel]
  simp only [tally,e,sub_smul]
  rw [integral_sub (test_integrable _ h _) (correction_int d M T h t),sub_sub_cancel]

theorem signed_exterior (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ M : Shape, q.sides = Cells.fine l M →
        ∀ (d : Fin n → ℂ) (a : Fin n → Label) (z : Fin n → Site (Cells.fine l M)),
          (∀ i, ‖d i‖ ≤ beta 1 q.a) →
            ‖tallyAt l τ k q d a z (Forest.exterior M (MarkFlow.radius (cooling l q))).w -
              tallyAt l τ k q d a z (unresolved r (MarkFlow.radius (cooling l q)))‖ ≤
                C*q.a^(j+1) := by
  obtain ⟨C,c,u⟩ := finite_corrections k h l p n r
  refine ⟨C,c,fun j => ?_⟩
  filter_upwards [u j] with q w M f d a z e
  have g : 0 < cooling l q := div_pos (beta_pos q) (by positivity)
  unfold tallyAt
  rw [← sub_div,tally_identity _ (MarkFlow.radius_nn g) (sent_int p _ _ _ _ _)]
  exact w M f d a z e

end YMCS.Marked.Shell.LocalPhase
end
