import TorusStressDetector
/-! The first distinct scalar energy is exactly the largest admissible finite-data decay exponent. -/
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
variable {A : ℝ → ι → ℝ} {Λ : ℝ → Filter ι}

theorem Reads.threshold (r : Reads Λ A f) (h : HeatList f X) (p : 0 < t)
    (e : PositiveAt Λ A t) :
    ∃ d, Edge X d ∧ Excited X d ∧ 0 < jump X d ∧
      (∀ μ, SparseBound Λ A μ ↔ μ ≤ jump X d) ∧
      Tendsto (readRate f) atTop (𝓝 (jump X d)) := by
  have m := (r.excited h p).mp e
  obtain ⟨d,u⟩ := edge_exists h
  have v := u.live h m
  refine ⟨d,u,v,jump_pos v,fun μ => ?_,u.rate h m⟩
  rw [r.bound h]
  exact ⟨fun b => b d v,fun q j a => q.trans (u.bound h j a)⟩

theorem Reads.dichotomy (r : Reads Λ A f) (h : HeatList f X) :
    ((∀ t, 0 < t → contrast f t = 0) ∧ ∀ μ, SparseBound Λ A μ) ∨
    (∃ d, Edge X d ∧ Excited X d ∧ 0 < jump X d ∧
      (∀ μ, SparseBound Λ A μ ↔ μ ≤ jump X d) ∧
      Tendsto (readRate f) atTop (𝓝 (jump X d))) := by
  by_cases v : ∃ j, Excited X j
  · exact Or.inr (r.threshold h one_pos ((r.excited h one_pos).mpr v))
  refine Or.inl ⟨fun t p => ?_,fun μ => (r.bound h).mpr fun j e => (v ⟨j,e⟩).elim⟩
  exact le_antisymm (le_of_not_gt fun a => v ((signal_iff h p).mp a)) (contrast_nonneg h p)

theorem Reads.positive_bound (r : Reads Λ A f) (h : HeatList f X) :
    ∃ μ : ℝ, 0 < μ ∧ SparseBound Λ A μ := by
  obtain ⟨μ,p,b⟩ := positive_separation h
  exact ⟨μ,p,(r.bound h).mpr b⟩

end YMCS.Marked.Stress
end
