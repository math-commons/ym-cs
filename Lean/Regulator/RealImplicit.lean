import StationaryRead

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)


def next (u : Value (J →₀ ℕ)) (x : I → ℂ) (i : I) :=
  evaluate u (A i) + readAt (Sum.elim x (readRows u T)) (N i)

variable {p q hr A N T}
theorem real_fixed [Fintype I] (a : Small p q hr A N T) (u : Value (J →₀ ℕ))
    {v : I → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1/2) (s : Solves A N T u v)
    (b : ∀ (x : I → ℝ), (∀ i, |x i| ≤ 1/2) →
      ∀ i, (next A N T u (fun j => x j) i).im = 0) :
    ∀ i, v i = ((v i).re:ℂ) := by
  let z := fun j => ((v j).re:ℂ)
  have e (j) : |(v j).re| ≤ 1/2 := (Complex.abs_re_le_norm _).trans (hv j)
  have h : ∀ i, ‖Sum.elim v (readRows u T) i‖ ≤ 1/2 := by
    rintro (i|j)
    · exact hv i
    exact small_read a.external u j
  have k : ∀ i, ‖Sum.elim z (readRows u T) i‖ ≤ 1/2 := by
    rintro (i|j)
    · simpa [z] using e i
    exact small_read a.external u j
  have d : ∀ i, ‖Sum.elim v (readRows u T) i - Sum.elim z (readRows u T) i‖ ≤ ‖v-z‖ := by
    rintro (i|j)
    · exact norm_le_pi_norm (v-z) i
    simp
  have f : ‖v-z‖ ≤ 1/2 * ‖v-z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    rw [Pi.sub_apply]
    have im : v i - z i = ((v i).im:ℂ) * Complex.I := by apply Complex.ext <;> simp [z]
    rw [im,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      ← sub_zero (v i).im,← b _ e i,← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [s i,next,add_sub_add_left_eq_sub]
    exact (read_lip (N i) h k (norm_nonneg _) d).trans
      (by nlinarith [row_norm _ _ _ _ a.nonlinear i,norm_nonneg (v-z)])
  exact congrFun (show v = z from sub_eq_zero.mp
    (norm_le_zero_iff.mp (by linarith [norm_nonneg (v-z)])))


end
end YMCS.ImplicitRows
