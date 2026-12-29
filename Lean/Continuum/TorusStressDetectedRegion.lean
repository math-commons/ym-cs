import TorusStressDetectForce
/-! A single cutoff excitation gives a nonempty patch with a genuinely positive gap inside every open region of spatial shapes. -/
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
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}
variable {S : Spectrum (rect P)} {d : ℕ}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {r : ℕ} {A : ℝ}

def activeRegion (k : ℤ) (U : Region) (μ : ℝ) :=
  ∀ w ∈ U, ∀ s : ℝ, 0 < s →
    PositiveAt (cutFilter w.1 w.2) (fun _ => cutSignal k) s ∧
    SparseBound (cutFilter w.1 w.2) (fun _ => cutSignal k) μ

theorem signal_regions (a : anySignal k) (v : IsOpen V) (e : (V ∩ spatial).Nonempty) :
    ∃ U : Region, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∩ spatial ∧
      ∃ μ : ℝ, 0 < μ ∧ activeRegion k U μ := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨z,b,g⟩ := e
  obtain ⟨x,j,n⟩ := _root_.mem_closure_iff.mp
    (sound_dense h.trace ((any_iff f h).mp a) g) V v b
  obtain ⟨U,d,m,w,μ,p,c⟩ := dense_bound h S (v.inter (sound_open h)) ⟨x,⟨j,n⟩,n.1⟩
  refine ⟨U,d,m,fun z e => ⟨(w e).1.1,(w e).2⟩,μ,p,fun z q s i => ?_⟩
  have r := (w q).2
  exact ⟨(cut_sound f h.trace r i).mpr (w q).1.2,
    ((cut_reads f r.1 r.2).bound (S.heat _ _ r.1 r.2)).mpr (c z q)⟩

end YMCS.Marked.Stress
end
