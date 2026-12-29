import TorusStressLevelTest
/-! The additional lower comparison is necessary and sufficient. At scalar rank one it is automatic. -/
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
variable {μ ν ε B K : ℝ}

lemma count_gives_gap (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (a : 0 < μ) (v : largeSplit S z d μ) (r : growing (keptCount k d)) :
    commonRate k := by
  refine ⟨μ/2,half_pos a,fun K g => ?_⟩
  filter_upwards [v K g,r K g,eventually_gt_atTop 0] with B h j b x e y l
  have c := b.trans_le e.1
  have t := b.trans_le l.1
  have u := S.heat _ _ c t
  exact ((cut_reads f c t).bound u).mpr
    (beyond_of_locked u (h _ e _ l) ((kept_iff f S c t).mp (j _ e _ l)))

theorem level_criterion (c : Candidate 1 k P) (w : finiteRank P r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ (commonRate k ↔ growing (keptCount k d)) ∧
      ∃ z : ℝ, Uniform (rect (relative P 1)) z (log d) := by
  obtain ⟨h,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra h.trace
  obtain ⟨z,d,μ,p,b,i,l,_,j⟩ := unit_result c w
  have v : largeSplit S z d μ := fun K g => (j S K g).2
  exact ⟨d,p,b,⟨gap_needs_count f S p i v,count_gives_gap f S i v⟩,z,l⟩

theorem single_rate (c : Candidate 1 k P) (w : finiteRank P 1) : commonRate k := by
  obtain ⟨d,_,b,a,_⟩ := level_criterion c w
  obtain ⟨h,f⟩ := relative_data c
  obtain ⟨S⟩ := spectra h.trace
  apply a.mpr
  intro K _
  filter_upwards [eventually_gt_atTop 0] with B p x e y l
  have r := p.trans_le e.1
  have s := p.trans_le l.1
  exact (kept_iff f S r s).mpr (b.trans (counted (S.heat _ _ r s)).1)

end YMCS.Marked.Stress
end
