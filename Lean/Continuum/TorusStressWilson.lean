import TorusStressSign
/-! The relative Wilson response has an unconditional limit as a distribution in the multiplier and a sharp point test. -/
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

lemma wilson_primitive (k : ℤ) :
    Primitive (fun q => balance q k) (fun q => drive q k) :=
  fun q _ => differential q k

lemma wilson_deriv (k : ℤ) :
    Primitive (fun q => drive q k) (fun q => bend q k) :=
  fun q _ => bend_deriv q k

lemma pressure_fixed (f : Replicas.Profile k P) (e : L ∈ sizes) (p : 0 < t) :
    Tendsto (fun q => balance q k t) (approach thermalNode L) (𝓝 (pressure P L t)) :=
  joint (r:=id) f e tendsto_id p tendsto_const_nhds

theorem wilson_mean (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    MeanLimit (approach thermalNode L) (fun q => balance q k) (stress P L 1) :=
  ⟨pressure P L,h.pressure_at e one_pos,
    (lt_mem_nhds (show (0:ℝ)<1 from one_pos)).mono fun _ j => pressure_fixed f e j⟩

theorem wilson_test (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes)
    (v : a ≠ 0) :
    Tendsto (fun q => drive q k 1) (approach thermalNode L) (𝓝 (stress P L 1)) ↔
    Pinch (approach thermalNode L) (weight a (fun q => balance q k)) (fun q => a*drive q k 1) :=
  (undo_weight v).symm.trans ((wilson_mean f h e).scaled a).iff_pinch

end YMCS.Marked.Stress
end
