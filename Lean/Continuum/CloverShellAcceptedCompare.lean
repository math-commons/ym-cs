import CloverShellAcceptedUnits
/-! Replace the complete rejection sum on both signed histories by two positive parts and a stopping-scale exponential. -/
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
variable {d : ℝ} {u₀ : Comparison.Budget}

def restCost (p : Setup l τ k) (ρ F : ℝ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ)
    (T₁ : Field q.sides → ℂ) (T₂ : Field s.sides → ℂ) :=
  let x := conditional A₁ (beta 1 q.a) k T₁
  let y := conditional A₂ (beta 1 s.a) k T₂
  (excessPrice p ρ F s A₂ T₂ + 8 * excessPrice p ρ F q A₁ T₁) +
    (averageCost p s I (fun U => y U - x U) + 8 * ε * averageCost p q J x)

theorem Matched.replace (b : Matched p m₀ ρ n m F q s A₁ A₂ J I ε) (e : 0 ≤ ε)
    (h : Continuous T₁) (w : Continuous T₂) :
    layerComparison p A₁ A₂ (beta 1 q.a) (beta 1 s.a) J I ε T₁ T₂ ≤
      9 * stopLoss l ρ F + restCost p ρ F q s A₁ A₂ J I ε T₁ T₂ := by
  have c := b.pair
  let x := conditional A₁ (beta 1 q.a) k T₁
  let y := conditional A₂ (beta 1 s.a) k T₂
  have d := average_eq p s I (fun U => y U - x U) c.fresh.origin
  have u := mul_le_mul_of_nonneg_left (c.weighted x) e
  rw [mul_left_comm] at u
  unfold layerComparison
  rw [mul_add,mul_add]
  have j := (c.old_part T₁).trans
    (mul_le_mul_of_nonneg_left (b.old.price c.old h) (by norm_num : (0:ℝ) ≤ 8))
  refine (add_le_add (b.fresh.price c.fresh w) (add_le_add (add_le_add d.le u) j)).trans_eq ?_
  dsimp only [restCost,x,y]
  ring

theorem Matched.compare (b : Matched p m₀ ρ n m F q s A₁ A₂ J I ε)
    (e : 0 ≤ ε) (h : Continuous T₁) (w : Continuous T₂)
    {z : ℂ} (y : expectation (beta 1 q.a) k T₁ = z) :
    ‖expectation (beta 1 s.a) k T₂ - z‖ ≤ 9 * stopLoss l ρ F +
      restCost p ρ F q s A₁ A₂ J I ε (fun U => T₁ U - z) (fun U => T₂ U - z) := by
  have t := cross_depth b.pair.old b.pair.fresh b.pair.compare h w (grid_nz k q) (grid_nz k s)
  unfold deepPrice at t
  rw [y] at t
  exact t.trans (b.replace e (h.sub continuous_const) (w.sub continuous_const))
end MarkFlow

end YMCS.Marked.Shell
end
