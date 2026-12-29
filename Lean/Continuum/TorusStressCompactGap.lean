import TorusStressCover
import TorusStressDense
/-! An exact criterion on compact sets of spatial shapes, including disconnected ones. -/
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

lemma family_within (h : Regular P) (S : Spectrum (rect P)) (e : z₀ ∈ spatial) (V : Region) :
    HeatFamily (𝓝[V] z₀) (along P) (atShape S) (along P z₀) (atShape S z₀) := by
  have w := family_at h S e
  exact ⟨w.base,w.lists.filter_mono nhdsWithin_le_nhds,
    fun _ p => (w.limits _ p).mono_left nhdsWithin_le_nhds⟩

theorem compact_iff (h : Regular P) (S : Spectrum (rect P)) (c : IsCompact V)
    (p : V ⊆ spatial) :
    CommonGap S V ↔
      ∀ z ∈ V, ∀ᶠ w in 𝓝[V] z, groundCount S w = groundCount S z := by
  constructor
  · rintro ⟨μ,m,u⟩ z e
    exact (family_within h S (p e) V).stable.mp
      ⟨μ,m,by filter_upwards [self_mem_nhdsWithin] with w i using u w i⟩
  intro b
  exact compact_lower (G:=fun w μ => Beyond (atShape S w) μ) c
    (fun _ _ _ _ e v j a => e.trans (v j a))
    (fun z e => (family_within h S (p e) V).stable.mpr (b z e))

theorem constant_gap (h : Regular P) (S : Spectrum (rect P)) (c : IsCompact V)
    (p : V ⊆ spatial) (m : ∀ w ∈ V, groundCount S w = d) : CommonGap S V := by
  refine (compact_iff h S c p).mpr fun z e => ?_
  filter_upwards [self_mem_nhdsWithin] with w i
  exact (m w i).trans (m z e).symm

end YMCS.Marked.Stress
end
