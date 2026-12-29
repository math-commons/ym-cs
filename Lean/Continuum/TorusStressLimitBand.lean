import TorusStressBandArea
/-! Statements for all actual shapes. The scalar spectrum carries the same finite tests as the aligned history construction. -/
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

def ScalarBand (k : ℤ) (V : Region) (μ : ℝ) :=
  ∀ w ∈ V, SparseBound (cutFilter w.1 w.2) (fun _ => cutSignal k) μ

lemma band_data (f : Replicas.Profile k P) (S : Spectrum (rect P)) (p : V ⊆ spatial) :
    ScalarBand k V μ ↔ ∀ w ∈ V, Beyond (atShape S w) μ := by
  have a (w) (b : w ∈ V) := (cut_reads f (p b).1 (p b).2).bound
    (X:=atShape S w) (S.heat _ _ (p b).1 (p b).2) (μ:=μ)
  exact ⟨fun v w e => (a w e).mp (v w e),fun v w e => (a w e).mpr (v w e)⟩

theorem actual_dense (k : ℤ) (p : IsOpen V) (e : (V ∩ spatial).Nonempty) :
    ∃ U : Region, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∩ spatial ∧
      ∃ μ : ℝ, 0 < μ ∧ ScalarBand k U μ := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨U,a,b,c,μ,d,g⟩ := dense_bound h S p e
  exact ⟨U,a,b,c,μ,d,(band_data f S (c.trans Set.inter_subset_right)).mpr g⟩

theorem actual_compact (k : ℤ) (c : IsCompact V) (p : V ⊆ spatial) :
    ∃ P, Regular P ∧ Replicas.Profile k P ∧ ∃ S : Spectrum (rect P),
      (∃ d, BandOver S V d) ∧
      ((∃ μ : ℝ, 0 < μ ∧ ScalarBand k V μ) ↔
        ∀ z ∈ V, ∀ᶠ w in 𝓝[V] z, groundCount S w = groundCount S z) := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  refine ⟨P,h,f,S,compact_band h S c p,?_⟩
  simp_rw [band_data f S p]
  exact compact_iff h S c p

end YMCS.Marked.Stress
end
