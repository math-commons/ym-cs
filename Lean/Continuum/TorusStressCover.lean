import TorusStressShapes
/-! A compact family admits a common positive lower bound whenever such bounds hold relatively locally. -/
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

lemma compact_lower {G : (ℝ × ℝ) → ℝ → Prop} (c : IsCompact V)
    (m : ∀ w, ∀ s t, 0 < s → s ≤ t → G w t → G w s)
    (h : ∀ w ∈ V, ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ v in 𝓝[V] w, G v μ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ V, G w μ := by
  let I := {s : ℝ // 0 < s}
  letI : Nonempty I := ⟨⟨1,one_pos⟩⟩
  let U (s : I) : Region := interior {v | v ∈ V → G v s.val}
  have b : V ⊆ ⋃ s, U s := by
    intro w e
    obtain ⟨s,p,u⟩ := h w e
    exact Set.mem_iUnion.mpr ⟨⟨s,p⟩,mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsWithin_iff.mp u)⟩
  have d : Directed (· ⊆ ·) U := by
    have a (s t : I) (e : s.val ≤ t.val) : U t ⊆ U s :=
      interior_mono (fun v h i => m v _ _ s.property e (h i))
    intro s t
    exact ⟨⟨min s.val t.val,lt_min s.property t.property⟩,
      a _ s (min_le_left _ _),a _ t (min_le_right _ _)⟩
  obtain ⟨s,u⟩ := c.elim_directed_cover U (fun _ => isOpen_interior) b d
  exact ⟨s.val,s.property,fun w e => interior_subset (u e) e⟩

def CommonGap (S : Spectrum (rect P)) (V : Region) :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ V, Beyond (atShape S w) μ

lemma compact_stable (S : Spectrum (rect P)) (c : IsCompact V) (m : V ⊆ stableShapes S) :
    CommonGap S V := by
  refine compact_lower (G:=fun w μ => Beyond (atShape S w) μ) c
    (fun _ _ _ _ e v j a => e.trans (v j a)) ?_
  intro w b
  obtain ⟨μ,p,h⟩ := (m b).2
  exact ⟨μ,p,h.filter_mono nhdsWithin_le_nhds⟩

end YMCS.Marked.Stress
end
