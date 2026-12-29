import LoopTimeHilbert
/-!
# Symmetric substitutions of histories give contractions on the generating span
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

def SymmetricOn (S : Data) (u : History → History) : Prop :=
  ∀ x y, overlap S (u x) y = overlap S x (u y)

def combine (φ : History → E) (u : History → History) : Formal →ₗ[ℂ] E :=
  Finsupp.linearCombination ℂ (φ ∘ u)

lemma Represents.unit (h : Represents S φ) (a : Euclidean S) (x : History) : ‖φ x‖ ≤ 1 := by
  have e := a.bound (reverse x.word ++ x.word)
  change ‖overlap S x x‖ ≤ 1 at e
  rw [← h.inner,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at e
  exact le_of_sq_le_sq (by simpa using e) zero_le_one

lemma Represents.vacuum (h : Represents S φ) (a : Euclidean S) : ‖φ empty‖ = 1 := by
  have e : ⟪φ empty,φ empty⟫_ℂ = 1 := (h.inner _ _).trans a.unit
  have p := congrArg norm e
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    norm_one] at p
  nlinarith only [p,norm_nonneg (φ empty)]

lemma SymmetricOn.iterate {u : History → History} (b : SymmetricOn S u) (n : ℕ) :
    SymmetricOn S (u^[n]) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply',b,ih,Function.iterate_succ_apply]

lemma SymmetricOn.inner {u : History → History} (b : SymmetricOn S u)
    (h : Represents S φ) (f g : Formal) :
    ⟪combine φ u f,combine φ u g⟫_ℂ = ⟪combine φ id f,combine φ (u ∘ u) g⟫_ℂ := by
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
      simp only [combine,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,
        Function.comp_apply,id_eq,h.inner,b x]

lemma Represents.bounded (h : Represents S φ) (a : Euclidean S) (f : Formal) :
    ∃ C : ℝ, ∀ u, ‖combine φ u f‖ ≤ C := by
  induction f using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add x z f _ _ ih =>
    obtain ⟨C,p⟩ := ih
    refine ⟨‖z‖+C,fun u => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (p _))
    rw [combine,Finsupp.linearCombination_single,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.unit a _)

lemma Represents.contraction (h : Represents S φ) (a : Euclidean S)
    {u : History → History} (b : SymmetricOn S u) (f : Formal) :
    ‖combine φ u f‖ ≤ ‖combine φ id f‖ := by
  obtain ⟨C,p⟩ := h.bounded a f
  let g := fun n : ℕ => ‖combine φ (u^[n]) f‖
  have w (n : ℕ) : 2 * g n ≤ g 0 + g (n+n) := by
    have y := norm_inner_le_norm (𝕜:=ℂ) (combine φ id f) (combine φ (u^[n] ∘ u^[n]) f)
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

#print axioms Represents.unit
#print axioms Represents.vacuum
#print axioms SymmetricOn.iterate
#print axioms SymmetricOn.inner
#print axioms Represents.bounded
#print axioms Represents.contraction

end YMCS.Torus.WilsonLoop.Time
