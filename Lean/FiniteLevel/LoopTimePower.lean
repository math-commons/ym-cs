import LoopTimeRational
/-!
# The exact continuous functional calculus at every real Euclidean time
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable [CompleteSpace E] (A : CommonTime.Flow E)

lemma rational_times (t : ℝ≥0) :
    ∃ m : ℕ → ℕ, Tendsto (fun n : ℕ => (m n:ℝ≥0) / (↑(n+1:ℕ):ℝ≥0)) atTop (𝓝 t) := by
  let m := fun n : ℕ => ⌊(t:ℝ) * ((n:ℝ)+1)⌋₊
  refine ⟨m,NNReal.tendsto_coe.mp ?_⟩
  simp only [NNReal.coe_div,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,NNReal.coe_add,NNReal.coe_one]
  have h : Tendsto (fun n : ℕ => (t:ℝ) - 1 / ((n:ℝ)+1)) atTop (𝓝 (t:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(t:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    have v : 0 < (n:ℝ)+1 := by positivity
    rw [le_div_iff₀ v,sub_mul,div_mul_cancel₀ _ v.ne']
    unfold m
    linarith only [Nat.lt_floor_add_one ((t:ℝ)*((n:ℝ)+1))]
  intro n
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (Nat.floor_le (by positivity))

lemma power_continuous (B : E →L[ℂ] E) {t : ℝ≥0} (h : 0 < t) :
    ContinuousAt (fun s : ℝ≥0 => B ^ (s:ℝ)) t := by
  have k := ContinuousFunctionalCalculus.isCompact_spectrum (R:=ℝ≥0) B
  let f := fun (s x : ℝ≥0) => x ^ (s:ℝ)
  refine continuousAt_cfc_fun (a:=B) (f:=f) ?_ (Eventually.of_forall fun s =>
    (NNReal.continuous_rpow_const s.coe_nonneg).continuousOn)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x _
  let g := 𝓝 t ×ˢ 𝓝[spectrum ℝ≥0 B] x
  have d : Tendsto Prod.snd g (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have p : Tendsto (fun z : ℝ≥0 × ℝ≥0 => (z.1:ℝ)) g (𝓝 (t:ℝ)) :=
    NNReal.tendsto_coe.mpr tendsto_fst
  have a : Tendsto (fun z => f t z.2) g (𝓝 (f t x)) :=
    ((NNReal.continuous_rpow_const t.coe_nonneg).tendsto x).comp d
  have b : Tendsto (fun z => f z.1 z.2) g (𝓝 (f t x)) :=
    (NNReal.continuousAt_rpow (x:=x) (y:=(t:ℝ)) (.inr h)).tendsto.comp (d.prodMk_nhds p)
  exact (a.prodMk_nhds b).mono_right (nhds_le_uniformity _)

theorem power (t : ℝ≥0) : A.T t = A.T 1 ^ (t:ℝ) := by
  rcases t.coe_nonneg.eq_or_lt with h|h
  · have z : t = 0 := NNReal.coe_eq_zero.mp h.symm
    rw [z,NNReal.coe_zero,zero A,CFC.rpow_zero (A.T 1) (positive A 1)]
  obtain ⟨m,b⟩ := rational_times t
  apply ContinuousLinearMap.ext
  intro x
  have v := (orbit_continuous A x (t:=t) h).tendsto.comp b
  have u := ((power_continuous (A.T 1) (t:=t) h).clm_apply
    (continuousAt_const (y:=x))).tendsto.comp b
  refine tendsto_nhds_unique_of_eventuallyEq v u (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,NNReal.coe_div,NNReal.coe_natCast,
    fraction A (m n) (Nat.succ_ne_zero n)]

theorem norm_continuous {t : ℝ≥0} (h : 0 < t) : ContinuousAt A.T t := by
  have q : A.T = fun s : ℝ≥0 => A.T 1 ^ (s:ℝ) := funext (power A)
  rw [q]
  exact power_continuous _ h

end Transfer

#print axioms Transfer.rational_times
#print axioms Transfer.power_continuous
#print axioms Transfer.power
#print axioms Transfer.norm_continuous

end YMCS.Torus.WilsonLoop.Time
