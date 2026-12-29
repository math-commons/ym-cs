import LoopTimeChainAction
/-!
# Time translations act contractively even for mesh-dependent delays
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
def Balanced (R : Kernel l u C) (v : Chain u → Chain u) :=
  ∀ x y, R.val (v x) y = R.val x (v y)

def mix (ω : Chain u → E) (v : Chain u → Chain u) := Finsupp.linearCombination ℂ (ω ∘ v)

lemma Balanced.iterate {op : Chain u → Chain u} (b : Balanced R op) (n : ℕ) :
    Balanced R (op^[n]) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply',b,ih,Function.iterate_succ_apply]

lemma Balanced.inner {op : Chain u → Chain u} (b : Balanced R op)
    (h : Realized R ω) (f g : Formal u) :
    ⟪mix ω op f,mix ω op g⟫_ℂ = ⟪mix ω id f,mix ω (op ∘ op) g⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add x z f _ _ ih =>
    rw [map_add,map_add,inner_add_left,inner_add_left,ih]
    congr 1
    clear ih
    induction g using Finsupp.induction with
    | zero => simp
    | single_add y t g _ _ ih =>
      rw [map_add,map_add,inner_add_right,inner_add_right,ih]
      congr 1
      simp only [mix,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,
        Function.comp_apply,id_eq,h.inner,b x]


namespace Realized
variable (a : Realized R ω)
include a

lemma bounded (s : Delay u) (f : Formal u) : ∃ D : ℝ, ∀ n, ‖mix ω ((push s)^[n]) f‖ ≤ D := by
  induction f using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add x z f _ _ ih =>
    obtain ⟨D,p⟩ := ih
    obtain ⟨M,q⟩ := R.bounded x.final
    refine ⟨‖z‖*Real.sqrt M + D,fun n => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (p _))
    rw [mix,Finsupp.linearCombination_single,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖ω ((push s)^[n] x)‖ ≤ _
    apply Real.le_sqrt_of_sq_le
    have r : ((push s)^[n] x).final = x.final := by
      induction n with
      | zero => rfl
      | succ n h => rw [Function.iterate_succ_apply']; exact h
    have t := q _ r
    rw [← a.inner,inner_self_eq_norm_sq_to_K] at t
    change ((↑‖ω _‖ : ℂ)^2).re ≤ M at t
    simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using t

lemma delay_contraction (s : Delay u) (f : Formal u) : ‖lc (ω ∘ push s) f‖ ≤ ‖lc ω f‖ := by
  let op := push s
  have b : Balanced R op := R.balanced s
  have h := a
  obtain ⟨C,p⟩ := a.bounded s f
  let g := fun n : ℕ => ‖mix ω (op^[n]) f‖
  have w (n : ℕ) : 2 * g n ≤ g 0 + g (n+n) := by
    have y := norm_inner_le_norm (𝕜:=ℂ) (mix ω id f) (mix ω (op^[n] ∘ op^[n]) f)
    rw [← (b.iterate n).inner h,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),← Function.iterate_add] at y
    change g n ^ 2 ≤ g 0 * g (n+n) at y
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith only [y,sq_nonneg (g 0 - g (n+n))]
  have q (m n : ℕ) : 2^m * (g n - g 0) ≤ C - g 0 := by
    induction m generalizing n with
    | zero => rw [pow_zero,one_mul]; exact sub_le_sub (p _) le_rfl
    | succ m ih =>
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by linarith only [w n] :
        2 * (g n - g 0) ≤ g (n+n) - g 0) (by positivity)).trans (ih _)
  change g 1 ≤ g 0
  by_contra! v
  obtain ⟨m,e⟩ := pow_unbounded_of_one_lt ((C-g 0)/(g 1-g 0)) (by norm_num : (1:ℝ)<2)
  exact (not_lt.mpr (q m 1)) ((div_lt_iff₀ (sub_pos.mpr v)).mp e)



theorem shift_map [CompleteSpace E] (s : Delay u) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ 1 ∧ ∀ x, T (ω x) = ω (push s x) := by
  obtain ⟨T,k,p⟩ := extend a.total (a.delay_contraction s)
  refine ⟨T,k,fun x => ?_⟩
  simpa only [lc,Finsupp.linearCombination_single,Function.comp_apply,one_smul] using
    p (Finsupp.single x 1)

end Realized

end Chains
end Mixed

#print axioms Mixed.Chains.Balanced.iterate
#print axioms Mixed.Chains.Balanced.inner
#print axioms Mixed.Chains.Realized.bounded
#print axioms Mixed.Chains.Realized.delay_contraction
#print axioms Mixed.Chains.Realized.shift_map

end YMCS.Torus.WilsonLoop.Time
