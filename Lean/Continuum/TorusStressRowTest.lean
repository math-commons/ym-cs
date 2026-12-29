import TorusStressWindows
/-! A triangular row criterion for the bare Wilson derivative and the first clover reading. -/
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

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {G : ι → ℝ → ℝ}

lemma Primitive.triangles (p : Primitive B F) (d : Primitive F G) (c : ∀ i, OnPos (G i))
    (v : a ≠ 0) (w : MeanLimit l B z) :
    Tendsto (fun i => F i 1) l (𝓝 z) ↔ Wedges l (weight a G) := by
  have h (i : ι) : OnPos (weight a G i) := fun _ q => continuousAt_const.mul (c i _ q)
  exact (undo_weight v).symm.trans
    ((w.scaled a).triangles (p.weighted a) (d.weighted a) h)

lemma wilson_rows (k : ℤ) (e : L ∈ sizes) (v : a ≠ 0) :
    Tendsto (fun q => drive q k 1 - sheetRead k q) (approach thermalNode L) (𝓝 0) ↔
    Wedges (approach thermalNode L) (weight a (fun q => bend q k)) := by
  obtain ⟨P,h,f⟩ := actual k
  exact (same_reading (sheet_limit f h e)).symm.trans
    ((wilson_primitive k).triangles (wilson_deriv k)
      (fun q _ => bend_cont q k) v (wilson_mean f h e))

lemma mark_primitive (k : ℤ) :
    Primitive (fun q => mark q k) (fun q => feedback q k) :=
  fun q _ => mark_deriv q k

lemma markMean.rows (w : markMean k L z) (v : a ≠ 0) :
    Tendsto (firstReal k) (approach thermalNode L) (𝓝 z) ↔
    Wedges (approach thermalNode L) (weight a (fun q => feedback q k)) := by
  simpa only [mark_unit] using (thru_mark k).triangles
    (mark_primitive k) (fun q _ => feedback_cont q k) v (z:=z) (l:=approach thermalNode L) w

end YMCS.Marked.Stress
end
