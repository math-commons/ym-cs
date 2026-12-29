import TorusStressMassLimit
/-! Uniform initial trace bound for every bare signed rectangle near a compact spatial family. -/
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
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

lemma Near.meet {G H : Mesh 1 → Prop} (g : Near V G) (h : Near V H) :
    Near V (fun q => G q ∧ H q) := by
  obtain ⟨r,a,b⟩ := g
  obtain ⟨s,c,d⟩ := h
  refine ⟨min r s,lt_min a c,fun w e q i j => ?_⟩
  exact ⟨b w e q (lt_min_iff.mp i).1 (lt_min_iff.mp j).1,
    d w e q (lt_min_iff.mp i).2 (lt_min_iff.mp j).2⟩

theorem mass_cap (k : ℤ) (c : IsCompact V) (p : V ⊆ spatial) :
    ∃ C : ℝ, 0 < C ∧ Near V (fun q => rawMass k q q.ref.val < C) := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  have u : ContinuousOn (fun w => effective (along P w) 1) V :=
    fun w e => ((family_at h S (p e)).approx one_pos).mono_left nhdsWithin_le_nhds
  obtain ⟨B,b⟩ := c.bddAbove_image u
  let C := |B|+1
  have g : Tube V (fun q => initialMass k q < C) := by
    refine (tube_iff c _).mpr fun w e => ?_
    have d := (family_at h S (p e)).base
    have v : effective (along P w) 1 ≤ B := b (Set.mem_image_of_mem _ e)
    have y := (effective_ge d one_pos).trans (v.trans (le_abs_self B))
    exact (initial_limit f S one_pos (p e).1 (p e).2).eventually (gt_mem_nhds
      (y.trans_lt (lt_add_one _)))
  exact ⟨C,by unfold C; positivity,g.reset⟩

end YMCS.Marked.Stress
end
