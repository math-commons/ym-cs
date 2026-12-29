import TorusStressRunout
/-! A common decay rate and prefactor on expanding spatial regions, with the refinement tolerance chosen after the physical size. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

def LargeVolumes (k : ℤ) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (μ C : ℝ), 0 < d ∧ d ≤ r ∧ 0 < μ ∧ 0 < C ∧
    ∀ K : ℝ, 1 ≤ K → ∀ᶠ B : ℝ in atTop,
      Near (squareRegion B K) (LongTail k d B μ C)

theorem expanding_of_result (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (w : Result (rect P) r) : LargeVolumes k r := by
  obtain ⟨z,d,μ,a,b,p,_,_,u⟩ := w
  have v := pref_pos d
  refine ⟨d,μ/4,49*pref d,a,b,by positivity,by positivity,fun K e => ?_⟩
  obtain ⟨g,j⟩ := u S K e
  filter_upwards [g,j,eventually_gt_atTop (0:ℝ)] with B y m i
  have t : B ∈ Set.Icc B (K*B) := ⟨le_rfl,le_mul_of_one_le_left i.le e⟩
  have l : Tube (squareRegion B K) (LongTail k d B (μ/4) (49*pref d)) := by
    refine (tube_iff (square_compact B K) _).mpr fun z₀ c => ?_
    exact at_size f S a p v i (i.trans_le c.1.1) (i.trans_le c.2.1)
      (y _ t _ c.1 _ c.2) (m _ c.1 _ c.2).2
  exact l.reset

theorem expanding_of_rank (c : Candidate 1 k P) (w : finiteRank P r) : LargeVolumes k r := by
  obtain ⟨h,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra h.trace
  exact expanding_of_result f S (unit_result c w)

end YMCS.Marked.Stress
end
