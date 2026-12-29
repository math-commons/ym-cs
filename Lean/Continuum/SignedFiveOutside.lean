import SignedFiveOutgoing
/-! A first outgoing rejection estimate with no small-volume condition. -/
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

def OutsideAt (l : ℕ+) (τ : ℝ) (k : ℤ) (j : ℕ) (q : Mesh 1) (M : Shape) :=
  ∀ (x : Site M) (f : Comparison.Test M), Facial x f →
    Forces x (MarkFlow.radius (cooling l q)) f →
    ∀ J : Field (Cells.fine l M) → ℂ, Measurable J → (∀ U, ‖J U‖ ≤ 1) →
      Box (spanFine l) (fun U => J (slide (root l x) U)) →
        ‖outgoing (beta 1 q.a) k (cooling l q/τ) f J‖ ≤ 3*q.a^(j+1)

theorem outgoing_rate (k : ℤ) (h : L ∈ sizes) (l : ℕ+) (p : 0 < τ) (j : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ M : Shape, q.sides = Cells.fine l M →
      OutsideAt l τ k j q M := by
  have b : 0 < (l.val:ℝ) := by positivity
  filter_upwards [noise_rate L l p (j+1),
    signed_discount k h b (portion_pos l) (spanFine l) j] with q y z M e x f a d J u v w
  have g : 0 < cooling l q := div_pos (beta_pos q) b
  rw [e] at z
  exact z.outgoing_bound (div_pos g p).le a d (MarkFlow.radius_nn g) (y M e) u v w

lemma OutsideAt.one {q : Mesh 1} {j : ℕ} (h : OutsideAt l τ k j q M) (x : Site M) (i : Axis) :
    ‖outgoing (beta 1 q.a) k (cooling l q/τ)
      (Forest.badFace (MarkFlow.radius (cooling l q)) (x,i))
      (fun _ : Field (Cells.fine l M) => 1)‖ ≤ 3*q.a^(j+1) := by
  have d := face_alarm x i (MarkFlow.radius (cooling l q))
  exact h x _ d.1 d.2 _ measurable_const (fun _ => norm_one.le)
    ⟨measurable_const,fun _ => norm_one.le,fun _ _ _ => rfl⟩

end YMCS.Marked.Shell.LocalPhase
end
