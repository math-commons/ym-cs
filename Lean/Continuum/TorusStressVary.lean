import TorusStressOneWindow
/-! The limiting first reading controls every shrinking nontrivial multiplier interval, with no sign restriction on its displacement. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}
variable {U H : Mesh 1 → ℝ}
variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}

lemma Primitive.any_sample (p : Primitive B F) (i : ι) (h : 0 < t) (j : t ≠ 1) :
    ∃ s ∈ Set.uIcc 1 t, F i s = chord (B i) t := by
  rcases lt_or_gt_of_ne j with e|e
  · obtain ⟨s,u,v⟩ := p.sample i h e
    rw [← slope_def_field,slope_comm,slope_def_field] at v
    exact ⟨s,by rw [Set.uIcc_of_ge e.le]; exact Set.Ioo_subset_Icc_self u,v⟩
  obtain ⟨s,u,v⟩ := p.sample i one_pos e
  exact ⟨s,by rw [Set.uIcc_of_le e.le]; exact Set.Ioo_subset_Icc_self u,v⟩

lemma PointData.any_average (w : PointData k P) (e : L ∈ sizes)
    (c : ∀ q, 0 < U q ∧ U q ≠ 1) (m : Tendsto U (approach thermalNode L) (𝓝 1)) :
    Tendsto (fun q => averageAt (mark q k) (U q)) (approach thermalNode L) (𝓝 (P L)) := by
  choose s u v using fun q => (thru_mark k).any_sample q (c q).1 (c q).2
  have a : Tendsto (fun _ : Mesh 1 => (1:ℝ)) (approach thermalNode L) (𝓝 1) := tendsto_const_nhds
  have y : Tendsto s (approach thermalNode L) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using a.min m) (by simpa using a.max m) (fun q => (u q).1) (fun q => (u q).2)
  rw [← w.unit e]
  exact (w.joint e (Q:=id) tendsto_id one_pos y).congr fun q => (v q).trans (chord_thru _ _)

theorem PointData.any_wedge (w : PointData k P) (e : L ∈ sizes)
    (c : ∀ q, 0 < U q ∧ U q ≠ 1) (m : Tendsto U (approach thermalNode L) (𝓝 1)) :
    Tendsto (fun q => wedge (feedback q k) (U q)) (approach thermalNode L) (𝓝 0) := by
  exact ((same_reading (w L e)).mp (w.any_average e c m)).congr
    fun q => (mean_error q k (c q).1 (c q).2).symm

end YMCS.Marked.Stress
end
