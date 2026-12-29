import CloverResponseProfile
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Uniform convergence of the relative-coupling pressure against continuous tests. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1} {d : ι → ℝ}

variable {P : Period → ℝ} {w : ℝ → ℝ}

theorem locally_uniform (c : Profile k P) (h : L ∈ sizes)
    (q : ContinuousOn w (Set.Ioi 0)) :
    TendstoLocallyUniformlyOn (fun r t => balance r k t * w t)
      (fun t => pressure P L t * w t) (approach thermalNode L) (Set.Ioi 0) := by
  refine isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
  intro x a
  let f := (approach (thermalNode (R:=1)) L) ×ˢ 𝓝 x
  have p : 0 < x := a
  have b : Tendsto (@Prod.snd (Mesh 1) ℝ) f (𝓝 x) := tendsto_snd
  have d := (q.continuousAt (isOpen_Ioi.mem_nhds a)).tendsto.comp b
  have e := ((pressure_cont c.1 h p).tendsto.comp b).mul d
  have y := (joint c h (l:=f) (r:=Prod.fst) tendsto_fst p b).mul d
  exact (e.prodMk_nhds y).mono_right (nhds_le_uniformity _)

theorem uniform_interval (c : Profile k P) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u)
    (q : ContinuousOn w (Set.Ioi 0)) :
    TendstoUniformlyOn (fun r x => balance r k x * w x) (fun x => pressure P L x * w x)
      (approach thermalNode L) (Set.uIcc t u) :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc).mp
    ((locally_uniform c h q).mono fun _ e => lt_of_lt_of_le (lt_min a b) e.1)

theorem test_pressure (c : Profile k P) (h : L ∈ sizes) (a : 0 < t) (b : 0 < u)
    (q : ContinuousOn w (Set.Ioi 0)) :
    Tendsto (fun r => ∫ x in t..u, balance r k x * w x) (approach thermalNode L)
      (𝓝 (∫ x in t..u, pressure P L x * w x)) := by
  letI : (approach (thermalNode (R:=1)) L).IsCountablyGenerated := by
    unfold approach
    infer_instance
  apply (uniform_interval c h a b q).tendsto_intervalIntegral_of_continuousOn
  refine .of_forall fun r => ?_
  have y : Set.uIcc t u ⊆ Set.Ioi (0:ℝ) := fun _ e => lt_of_lt_of_le (lt_min a b) e.1
  exact ContinuousOn.mul (fun x e =>
    (differential r k (y e)).continuousAt.continuousWithinAt) (q.mono y)

end YMCS.Marked.Replicas
end
