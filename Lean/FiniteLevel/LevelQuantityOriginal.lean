import LevelQuantityTransfer
/-!
# Two-sided control after subtracting the stationary constant
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Weak

open YMCS.Contour
open YMCS.Torus YMCS.Torus.Vacuum Slice Forest Comparison.Window Angular
open Bend
variable {l : ℕ+} {M : Shape} {r : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : Free l M → Shift Colour.Triple F} {A : (Free l M → F) → ℂ}
    {P D : Modes l M → ℂ} {z c : ℂ}
variable (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]
variable {α : Type} [Fintype α]

theorem original (T : Terms (Free l M) α Colour.Triple r)
    (hr : 0 < r) (small : ∀ i, row T i ≤ 1/1048576)
    (m : ∀ i, (p i).K = Metric.closedBall 0 r)
    (h : ∀ w ∈ sweep p (Metric.closedBall 0 r), AnalyticAt ℂ A w)
    (start : ∀ x ∈ balls l M r, A (fun i => (p i).embed (x i)) =
      Bend.weight (fun X => YMCS.SignedCover.TiltDisk.rotate z (P X)) x)
    (finish : ∀ x ∈ balls l M r, A (fun i => (p i).motion 1 (x i)) *
      (∏ i, (1+(p i).slope (x i))) = c * Bend.weight (fun X => ∑ a, T.f a X) x) :
    ∃ Q, Within (2*Fintype.card (Free l M)) Q ∧ CubeTest.part ν r P z = c*Q := by
  obtain ⟨J,eq,cost⟩ := bound T ν hr (by simp [Colour.Triple,Axis]) small
  refine ⟨_,cost,equality ν hr m h start ?_⟩
  intro x hx
  rw [finish x hx]
  have t : ∀ i, ‖x i‖ ≤ r := by
    rw [balls_pi] at hx
    simpa [Set.mem_pi] using hx
  rw [Bend.weight,Bend.weight,eq x t]

#print axioms original

end Quantity

end YMCS.Level.PureGuard
