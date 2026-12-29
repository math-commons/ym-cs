import CloverShellOriginCost
/-! Control every signed centered moment by visible marginal norms on one tile and on the union of its marked tiles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def markedCost (o : Mesh 1) (k : ℤ) (C : ℝ) (n : ℕ) :=
  momentBound 1 (originCost o.sides (beta 1 o.a) k C) C (n+n)

lemma raw_power_bound (k : ℤ) (t : pureCap o C) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site o.sides) :
    power (beta 1 o.a) (rawArray k o p x) ≤ markedCost o k C n :=
  double_cost (beta_pos o) t.2 (Real.sqrt_nonneg _) hn p x (centerList k o p x)
    (fun i => center_tile (beta_pos o) k t.1 t.2 (x i) (p i))

lemma array_visible (k : ℤ) (t : pureCap o C) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site o.sides) :
    (o.a^(3*n) * ‖expectation (beta 1 o.a) k (array o.a k p x x)‖)^2 ≤
      visibleCost (printSet x) (beta 1 o.a) k * markedCost o k C n := by
  rw [array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg o.pos.le,
    mul_div_cancel₀ _ (pow_pos o.pos _).ne']
  have y := (beta_pos o).le
  have z : Continuous (rawArray k o p x) := shifted_cont _ _ _ _
  exact (visible_square y k z (confined_shift t.1 _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (raw_power_bound k t hn p x) (zero_le_one.trans (visible_lower y _ _)))

theorem moving_visible (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : Observation 1 n in approach fieldNode X, ∀ p : Fin n → Label,
      (r.grid.a^(3*n) * ‖localRead k p r‖)^2 ≤
        visibleCost (printSet r.node) (beta 1 r.grid.a) k * markedCost r.grid k C n := by
  obtain ⟨C,_,q,_,h⟩ := both_faces l.1
  refine ⟨C,q,?_⟩
  filter_upwards [(grid_tends X).eventually h] with r t p
  exact array_visible k t.1 hn p r.node

end YMCS.Marked.Shell
end
