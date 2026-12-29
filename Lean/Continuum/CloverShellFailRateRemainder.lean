import CloverShellFailRateAverage
/-! Split the normalized rejected part into its early cost and the later failures plus terminal exterior. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}

def later (p : Setup l τ k) (j : ℕ) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :=
  let D := fun U => density (beta 1 q.a) k U * T U
  (A.lateCost j D + eventCost (Forest.exterior M p.r₀) (A.send D)) / ‖num q k‖

lemma layer_parts (p : Setup l τ k) (j : ℕ) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :
    layerPrice A p.r₀ (beta 1 q.a) k T / ‖num q k‖ =
      front (q:=q) k j A T + later p j q A T := by
  unfold layerPrice layerCost front later
  rw [A.split j,add_assoc,add_div]

lemma layer_positive (A : Channel N M) (t β : ℝ) (k : ℤ) (T : Field N → ℂ) :
    0 ≤ layerPrice A t β k T := by
  have pos {X : Shape} (c : Comparison.Test X) (Y : Field X → ℂ) : 0 ≤ eventCost c Y :=
    integral_nonneg (fun U => mul_nonneg (norm_nonneg _) (c.lo U))
  apply add_nonneg _ (pos _ _)
  induction A with
  | stay => exact le_rfl
  | step _ _ _ ih => exact add_nonneg ih (pos _ _)

lemma Chosen.old_part (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε) (T : Field q.sides → ℂ) :
    ‖I.a 1 / num s k‖ * (layerPrice A₁ p.r₀ (beta 1 q.a) k T / ‖J.a 1‖) ≤
      8 * (layerPrice A₁ p.r₀ (beta 1 q.a) k T / ‖num q k‖) := by
  rw [← mul_div_assoc,mul_div_right_comm,← mul_div_assoc (8:ℝ),mul_div_right_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_right c.ratio (layer_positive _ _ _ _ _)

end MarkFlow

end YMCS.Marked.Shell
end
