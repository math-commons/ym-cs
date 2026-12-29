import LoopTimeChainHilbert
/-!
# A mixed Wilson insertion acts by a contraction on the joint span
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor

variable {R : Kernel l u C} {ω : Chain u → E}

def label (j : ℕ) (x : Chain u) := x.insert j
def push (z : Delay u) (x : Chain u) := x.shift z

lemma Kernel.insert (R : Kernel l u C) (j : ℕ) (x y : Chain u) :
    R.val (label j x) y = R.val x (label j y) := by
  refine tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (R.limit _ _) ?_
  refine Eventually.of_forall fun i => ?_
  simp only [observed,label,Chain.insert_fn,site]
  refine congrArg (expectation _ _) (funext fun U => ?_)
  simp only [attach,mirrored_value,neg_zero,map_mul,insertion_real]
  ring

lemma Kernel.balanced (R : Kernel l u C) (z : Delay u) (x y : Chain u) :
    R.val (push z x) y = R.val x (push z y) := by
  refine tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (R.limit _ _) ?_
  refine Eventually.of_forall fun i => ?_
  have p := x.continuous C l i
  have q := y.continuous C l i
  simp only [observed,push,Chain.shift_fn]
  rw [site_left,site_left]
  have k : (fun U => tr (z.tick i) (x.fn C l i) (shiftBy (-1) U)) =
      tr (z.tick i) (fun U => x.fn C l i (shiftBy (-1) U)) := by
    funext U
    simp only [tr,shift_sum,add_comm]
  rw [k]
  exact plane_symmetry _ _ (translate_cont _ p) q _

lemma lc_eq (v : Chain u → E) (f : Formal u) :
    lc v f = ∑ i : f.support, f i.val • v i.val := by
  rw [lc,Finsupp.linearCombination_apply]
  exact (sum_attach f.support (fun i => f i • v i)).symm

lemma square (v : Chain u → E) (f : Formal u) :
    (↑‖lc v f‖:ℂ)^2 =
    ∑ i : f.support, ∑ j : f.support, f i.val * conj (f j.val) * ⟪v j.val,v i.val⟫_ℂ := by
  refine (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (lc v f)).symm.trans ?_
  rw [lc_eq,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,inner_smul_left,mul_assoc]

variable (h : Realized R ω)
include h
lemma Realized.ext {x y : E} (p : ∀ z, ⟪x,ω z⟫_ℂ = ⟪y,ω z⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  suffices innerSL ℂ x = innerSL ℂ y from fun z => DFunLike.congr_fun this z
  apply ContinuousLinearMap.ext_on h.total
  rintro _ ⟨z,rfl⟩
  exact p _


theorem Realized.contraction (j : ℕ) (f : Formal u) :
    ‖lc (ω ∘ label j) f‖ ≤ ‖lc ω f‖ := by
  have b : 0 ≤ (↑‖lc ω f‖:ℂ)^2 - (↑‖lc (ω ∘ label j) f‖:ℂ)^2 := by
    rw [square,square]
    simpa only [Function.comp_apply,h.inner,label,mul_sub,sum_sub_distrib] using
      R.contract (fun i : f.support => i.val) j (fun i => f i.val)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa only [Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re,sub_nonneg] using
    (Complex.nonneg_iff.mp b).1

theorem Realized.map [CompleteSpace E] (j : ℕ) :
    ∃ M : E →L[ℂ] E, ‖M‖ ≤ 1 ∧ ∀ x, M (ω x) = ω (label j x) := by
  obtain ⟨M,k,p⟩ := extend h.total (h.contraction j)
  refine ⟨M,k,fun x => ?_⟩
  simpa only [lc,Finsupp.linearCombination_single,Function.comp_apply,one_smul] using
    p (Finsupp.single x 1)


theorem Realized.coincide {x y : Chain u}
    (p : ∀ᶠ i in (u : Filter Index), x.fn C l i = y.fn C l i) : ω x = ω y := by
  apply h.ext
  intro z
  rw [h.inner,h.inner]
  refine tendsto_nhds_unique_of_eventuallyEq (R.limit _ _) (R.limit _ _) ?_
  exact p.mono fun i q => congrArg (fun f => site l i f (z.fn C l i)) q

end Chains
end Mixed

#print axioms Mixed.Chains.Kernel.insert
#print axioms Mixed.Chains.Kernel.balanced
#print axioms Mixed.Chains.lc_eq
#print axioms Mixed.Chains.square
#print axioms Mixed.Chains.Realized.ext
#print axioms Mixed.Chains.Realized.contraction
#print axioms Mixed.Chains.Realized.map
#print axioms Mixed.Chains.Realized.coincide

end YMCS.Torus.WilsonLoop.Time
