import LoopTimeMixedSectors
/-!
# Balanced shifts give contractions even on mixed linear combinations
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

open Transfer
variable {K : Combined l u C S} {ψ : Test → E}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {A : Model S F} {B : CommonTime.Flow G} {χ : StateWord → G}

def Balanced (K : Combined l u C S) (v : Test → Test) :=
  ∀ x y, K.val (v x) y = K.val x (v y)

def mix (ψ : Test → E) (v : Test → Test) := Finsupp.linearCombination ℂ (ψ ∘ v)

lemma Balanced.iterate {u : Test → Test} (b : Balanced K u) (n : ℕ) :
    Balanced K (u^[n]) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply',b,ih,Function.iterate_succ_apply]

lemma Balanced.inner {u : Test → Test} (b : Balanced K u)
    (h : Realized K ψ) (f g : Formal) :
    ⟪mix ψ u f,mix ψ u g⟫_ℂ = ⟪mix ψ id f,mix ψ (u ∘ u) g⟫_ℂ := by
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


namespace Sectors
variable (a : Sectors K ψ A B χ)
include a

lemma bounded (s : ℝ≥0) (f : Formal) : ∃ D : ℝ, ∀ n, ‖mix ψ ((push s)^[n]) f‖ ≤ D := by
  induction f using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add x z f _ _ ih =>
    obtain ⟨D,p⟩ := ih
    refine ⟨‖z‖*‖ψ x‖ + D,fun n => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (p _))
    rw [mix,Finsupp.linearCombination_single,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖ψ ((push s)^[n] x)‖ ≤ _
    induction n with
    | zero => exact le_rfl
    | succ n h =>
      rw [Function.iterate_succ_apply']
      exact (a.norm_shift _ _).trans h

lemma contraction (s : ℝ≥0) (f : Formal) : ‖lc (ψ ∘ push s) f‖ ≤ ‖lc ψ f‖ := by
  let u := push s
  have b : Balanced K u := K.balance s
  have h := a.joint
  obtain ⟨C,p⟩ := a.bounded s f
  let g := fun n : ℕ => ‖mix ψ (u^[n]) f‖
  have w (n : ℕ) : 2 * g n ≤ g 0 + g (n+n) := by
    have y := norm_inner_le_norm (𝕜:=ℂ) (mix ψ id f) (mix ψ (u^[n] ∘ u^[n]) f)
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


end Sectors

end Mixed

#print axioms Mixed.Balanced.iterate
#print axioms Mixed.Balanced.inner
#print axioms Mixed.Sectors.bounded
#print axioms Mixed.Sectors.contraction

end YMCS.Torus.WilsonLoop.Time
