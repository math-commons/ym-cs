import CloverShellCutWord
import CloverShellOptWord
/-! A single joint determinant cost controls the full signed product. The finite-window error pays only the corresponding local loss. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

open Torus.Vacuum.Forest

theorem joint_bound (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : Observation 1 n in approach fieldNode X, ∀ p : Fin n → Label,
      (r.grid.a^(3*n) * ‖localRead k p r‖)^2 ≤
        visibleCost (printSet r.node) (beta 1 r.grid.a) k * D := by
  obtain ⟨D,q,v⟩ := uniform_power k l.1 hn
  refine ⟨D,q,?_⟩
  filter_upwards [(grid_tends X).eventually v] with r h p
  rw [← array_local,array_raw,avg_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg r.grid.pos.le,mul_div_cancel₀ _ (pow_pos r.grid.pos _).ne']
  have y := (beta_pos r.grid).le
  have z : Continuous (rawArray k r.grid p r.node) := shifted_cont _ _ _ _
  exact (visible_square y k z (confined_shift h.1 _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (h.2 _ _) (zero_le_one.trans (visible_lower y _ _)))

theorem joint_patch (k : ℤ) {X : Samples n} (l : X ∈ separated n) (hn : 1 ≤ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : Observation 1 n in approach fieldNode X,
      ∀ (p : Fin n → Label) (W : Finset (Site r.grid.sides)),
        (r.grid.a^(3*n) * ‖localRead k p r - patchRead k p r W‖)^2 ≤
          best W (printSet r.node) (beta 1 r.grid.a) k * D := by
  obtain ⟨D,q,v⟩ := uniform_power k l.1 hn
  refine ⟨D,q,?_⟩
  filter_upwards [(grid_tends X).eventually v] with r h p W
  rw [read_distance]
  exact best_bound (beta_pos r.grid).le k (shifted_cont _ _ _ _) W
    (confined_shift h.1 _ _ _ _) (h.2 _ _)

end Unpaired

end YMCS.Marked.Shell
end
