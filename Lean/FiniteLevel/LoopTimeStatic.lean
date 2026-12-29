import LoopTimeAtoms
/-!
# Static subspace and strong long-time transfer limit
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
variable (A : CommonTime.Flow E)

def static : Submodule ℂ E := (1 - A.T 1).ker

lemma static_closed : IsClosed (static A : Set E) :=
  (1 - A.T 1).isClosed_ker

instance static_complete [CompleteSpace E] : CompleteSpace (static A) :=
  (static_closed A).completeSpace_coe

lemma static_iff (x : E) : x ∈ static A ↔ CommonTime.invariant A x := by
  change (1 - A.T 1) x = 0 ↔ _
  rw [_root_.sub_apply,sub_eq_zero,one_apply_eq_self]
  exact ⟨fun h => CommonTime.invariant_of_one A h.symm,fun h => (h 1).symm⟩

lemma echo_self (x : E) (s t : ℝ≥0) : ⟪x,A.T (s+t) x⟫_ℂ = ⟪A.T s x,A.T t x⟫_ℂ := by
  rw [A.law,A.symm]

lemma echo_norm (x : E) (s : ℝ≥0) : (⟪x,A.T (s+s) x⟫_ℂ).re = ‖A.T s x‖^2 := by
  rw [echo_self,← RCLike.re_to_complex,inner_self_eq_norm_sq]

variable [CompleteSpace E]

lemma orbit_cauchy (x : E) : Cauchy (Filter.map (fun t => A.T t x) atTop) := by
  let f : Filter (ℝ≥0 × ℝ≥0) := atTop ×ˢ atTop
  have l : Tendsto (fun p : ℝ≥0 × ℝ≥0 => p.1+p.1) f atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_fst
  have r : Tendsto (fun p : ℝ≥0 × ℝ≥0 => p.2+p.2) f atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_snd
  have m : Tendsto (fun p : ℝ≥0 × ℝ≥0 => p.1+p.2) f atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_snd
  have g := late_limit A x
  have k := ((g.comp l).sub ((g.comp m).const_mul 2)).add (g.comp r)
  let e := (distribution A x).real (atom 1)
  rw [show e - 2*e + e = 0 by ring] at k
  have w := k.sqrt
  rw [Real.sqrt_zero] at w
  refine cauchy_map_iff.mpr ⟨by infer_instance,tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  refine w.congr fun p => ?_
  simp only [Function.comp_apply,echo_self,dist_eq_norm,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  rw [← norm_sub_sq (𝕜:=ℂ),Real.sqrt_sq (norm_nonneg _)]

theorem orbit_limit (x : E) :
    Tendsto (fun t => A.T t x) atTop (𝓝 ((static A).starProjection x)) := by
  obtain ⟨y,h⟩ := CompleteSpace.complete (orbit_cauchy A x)
  change Tendsto (fun t => A.T t x) atTop (𝓝 y) at h
  suffices e : (static A).starProjection x = y by rw [e]; exact h
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (static_iff A _).mpr
    intro s
    have e : Tendsto (fun t => s+t) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_left le_rfl) tendsto_id
    apply tendsto_nhds_unique_of_eventuallyEq (((A.T s).continuous.tendsto y).comp h) (h.comp e)
    exact Eventually.of_forall fun t => (A.law _ _ _).symm
  intro w u
  rw [inner_sub_left,sub_eq_zero]
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (h.inner (tendsto_const_nhds (x:=w)))
  exact Eventually.of_forall fun t => by
    change ⟪x,w⟫_ℂ = ⟪A.T t x,w⟫_ℂ
    rw [A.symm,(static_iff A w).mp u]

theorem one_atom (x : E) :
    (distribution A x).real (atom 1) = ‖(static A).starProjection x‖^2 := by
  have e : Tendsto (fun t : ℝ≥0 => t+t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_self) tendsto_id
  have g := (late_limit A x).comp e
  simp only [Function.comp_def,echo_norm] at g
  exact tendsto_nhds_unique g ((orbit_limit A x).norm.pow 2)

end Transfer

#print axioms Transfer.static_closed
#print axioms Transfer.static_iff
#print axioms Transfer.echo_self
#print axioms Transfer.echo_norm
#print axioms Transfer.orbit_cauchy
#print axioms Transfer.orbit_limit
#print axioms Transfer.one_atom

end YMCS.Torus.WilsonLoop.Time
