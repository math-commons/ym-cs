import TorusStressRowFloor
import TorusStressWilson
/-! The stress comparison on the original regulator and on the retained histories. -/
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

lemma same_reading {X Y : ι → ℝ} (w : Tendsto Y l (𝓝 z)) :
    Tendsto X l (𝓝 z) ↔ Tendsto (fun i => X i - Y i) l (𝓝 0) := by
  constructor
  · intro e
    simpa only [sub_self] using e.sub w
  intro e
  simpa only [sub_add_cancel,zero_add] using e.add w

theorem sheet_test (k : ℤ) (e : L ∈ sizes) (v : a ≠ 0) :
    Tendsto (fun q => drive q k 1 - sheetRead k q) (approach thermalNode L) (𝓝 0) ↔
    Pinch (approach thermalNode L) (weight a (fun q => balance q k)) (fun q => a*drive q k 1) := by
  obtain ⟨P,h,f⟩ := actual k
  exact (same_reading (sheet_limit f h e)).symm.trans (wilson_test f h e v)

theorem FloorAt.response (w : FloorAt k L a) (e : L ∈ sizes) (m : a ≠ 0)
    (f : Replicas.Profile k P) (h : Regular P) :
    Tendsto (fun q => drive q k 1) (approach thermalNode L) (𝓝 (stress P L 1)) :=
  (wilson_mean f h e).by_lower (wilson_primitive k) (wilson_deriv k) m (w.lower e)

theorem FloorAt.histories (w : FloorAt k L a) (e : L ∈ sizes) (m : a ≠ 0)
    {τ θ : ℝ} {o : ℕ+} (p : 0 < τ) (u : 1 < o.val) (r : 0 < θ) (s : θ < 1) :
    Tendsto (fun q => drive q k 1 - active k o p θ q) (approach thermalNode L) (𝓝 0) := by
  obtain ⟨P,h,f⟩ := actual k
  exact (same_reading (active_limit f h p u r s e)).mp (w.response e m f h)

end YMCS.Marked.Stress
end
