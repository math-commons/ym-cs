import BulkSurplus
import BulkFloor
import BulkInfinite
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart Vacuum.Forest.Coupling
open Vacuum.Slice.Continuation.Combined.Axial (doubled halved input_ratio)
variable {a : ℝ} {m : ℕ+} {M : Shape}

def bare (k : ℤ) (β : ℝ) := fun M => (Z M β k).re

def SurfaceBound (k : ℤ) :=
  ∀ (g R : ℝ), 0 < g → 0 < R → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {a : ℝ}, 0 < a → a < δ → ∀ M : Shape, trim R a M →
      0 ≤ extra (bare k (beta g a)) M ∧ extra (bare k (beta g a)) M ≤ C*(a^2*area M)

theorem surface_bound (b : BoundedSurplus k) : SurfaceBound k := by
  intro g r q h
  let R := r/3
  have t : 0 < R := by unfold R; positivity
  obtain ⟨C,δ,u,v,e⟩ := b g R q t
  refine ⟨2*C/(R/2)^2,min δ (R/2),by positivity,by positivity,?_⟩
  intro a p j M g₀
  have j₁ := (lt_min_iff.mp j).1
  have j₂ := (lt_min_iff.mp j).2
  have j₃ := j₂.le.trans (half_le_self t.le)
  obtain ⟨m,y,f⟩ := Torus.count p (B := 2) (L := R) (by norm_num; linarith only [j₂]) le_rfl
  have z := (signed_heat_limit (by unfold beta; positivity : 0 ≤ beta g a) k).surface m.pos
    (double_full m) (half_half m) (tall_anchor p j₃ f (by rwa [show 3*R = r by unfold R; ring]))
  refine ⟨z.1,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (extra _ _)]
  apply le_trans (mul_le_mul_of_nonneg_right (lower_scale t j₃ f) z.1)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left z.2 (sq_nonneg _)) ?_
  rw [mul_left_comm (2*C)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by gcongr; exact e p j₁ m y f) (area_pos M).le) (sq_nonneg _)

end
end YMCS.Torus.ObservationGrid
