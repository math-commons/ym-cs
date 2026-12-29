import TorusStressTube
/-! Uniform bounds on the raw signed partition list around every compact set of positive spatial pairs. -/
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

def CutoffBand (k : ℤ) (V : Region) (d : ℕ) :=
  ∃ μ : ℝ, 0 < μ ∧ Tube V (suppressed k d μ)

theorem tube_band_iff (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (c : IsCompact V) (e : V ⊆ spatial) :
    CutoffBand k V d ↔ BandOver S V d := by
  constructor
  · rintro ⟨μ,p,b⟩
    refine ⟨μ,p,fun w a => ?_⟩
    letI := (cut_reads f (e a).1 (e a).2).live _ one_pos
    exact suppression_back f S (e a).1 (e a).2 (((tube_iff c _).mp b w a).frequently)
  rintro ⟨μ,p,b⟩
  exact ⟨μ/2,half_pos p,(tube_iff c _).mpr fun w a =>
    suppression f S (e a).1 (e a).2 (b w a) (half_lt_self p)⟩

theorem compact_cutoff (k : ℤ) (c : IsCompact V) (e : V ⊆ spatial) :
    ∃ d, CutoffBand k V d := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨d,b⟩ := compact_band h S c e
  exact ⟨d,(tube_band_iff f S c e).mpr b⟩

theorem cutoff_iff_count (f : Replicas.Profile k P) (h : Regular P)
    (S : Spectrum (rect P)) (c : IsCompact V) (e : V ⊆ spatial) :
    CutoffBand k V d ↔ ∀ w ∈ V, groundCount S w ≤ d :=
  (tube_band_iff f S c e).trans (band_iff h S c e)

end YMCS.Marked.Stress
end
