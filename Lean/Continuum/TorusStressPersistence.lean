import TorusStressCount
import TorusStressCeiling
/-! Uniform separation above the exact ground space is equivalent to stability of the multiplicity under a moving cutoff of spatial parameters. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A : ι → ℕ → ℝ} {F : ι → ℝ → ℝ}

theorem HeatFamily.lower (w : HeatFamily l F A f X) (p : 0 < μ)
    (g : ∀ᶠ i in l, Beyond (A i) μ) :
    ∀ᶠ i in l, multiplicity X ≤ multiplicity (A i) := by
  obtain ⟨t,a,b⟩ := (choose_late p (effective f 1 + 1)).exists
  have r := zero_lt_one.trans a
  have v := ((counted w.base).mass_lower w.base r).trans (effective_ge w.base r)
  have j : (multiplicity X:ℝ) - 1/2 < effective f t := by linarith
  filter_upwards [w.lists,g,(w.approx r).eventually (lt_mem_nhds j),
    (w.approx one_pos).eventually (gt_mem_nhds (lt_add_one _))] with i h u m n
  have k := (counted h).ceiling h u a
    (le_trans (mul_le_mul_of_nonneg_left n.le (exp_pos _).le) b)
  have q : (multiplicity X:ℝ) < (multiplicity (A i):ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast q)

theorem HeatFamily.stable (w : HeatFamily l F A f X) :
    (∃ μ : ℝ, 0 < μ ∧ ∀ᶠ i in l, Beyond (A i) μ) ↔
      ∀ᶠ i in l, multiplicity (A i) = multiplicity X := by
  constructor
  · rintro ⟨μ,p,g⟩
    filter_upwards [w.upper,w.lower p g] with i a b using le_antisymm a b
  intro e
  obtain ⟨t,p,u⟩ := w.ceiling
  refine ⟨log 2/t,div_pos (log_pos (by norm_num)) p,?_⟩
  filter_upwards [e,u,w.lists] with i v d h
  rw [← v] at d
  exact (counted h).window h p d.le

end YMCS.Marked.Stress
end
