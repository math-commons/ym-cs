import TorusStressMeasured
/-! A one-point limit forces convergence of both averages on every positive shrinking span, even when selected from the data. -/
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

variable {H : Mesh 1 → ℝ}

def Short (L : Period) (H : Mesh 1 → ℝ) : Prop :=
  (∀ q, 0 < H q ∧ H q < 1) ∧ Tendsto H (approach thermalNode L) (𝓝 0)

lemma Agrees.short {B : Mesh 1 → ℝ → ℝ}
    (w : Agrees (approach thermalNode L) B H z) : Short L H := ⟨w.1,w.2.1⟩

theorem PointData.on_short (w : PointData k P) (e : L ∈ sizes) (b : Short L H) :
    Agrees (approach thermalNode L) (fun q => Stress.thru (mark q k)) H (P L) := by
  have g {T : Mesh 1 → ℝ} (a : Tendsto T (approach thermalNode L) (𝓝 1)) :
      Tendsto (fun q => mark q k (T q)) (approach thermalNode L) (𝓝 (P L)) := by
    rw [← w.unit e]
    exact w.joint e (Q:=id) tendsto_id one_pos a
  refine ⟨b.1,b.2,?_,?_⟩
  · have z (q : Mesh 1) := (thru_mark k).sample q (sub_pos.mpr (b.1 q).2)
      (sub_lt_self _ (b.1 q).1)
    choose s u v using z
    have m : Tendsto s (approach thermalNode L) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using b.2.const_sub 1)
        tendsto_const_nhds (fun q => (u q).1.le) (fun q => (u q).2.le)
    refine (g m).congr fun q => ?_
    rw [v q,← slope_def_field,slope_comm,slope_def_field]
    rfl
  have z (q : Mesh 1) := (thru_mark k).sample q one_pos (lt_add_of_pos_right _ (b.1 q).1)
  choose s u v using z
  have m : Tendsto s (approach thermalNode L) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using b.2.const_add 1) (fun q => (u q).1.le) (fun q => (u q).2.le)
  exact (g m).congr v

end YMCS.Marked.Stress
end
