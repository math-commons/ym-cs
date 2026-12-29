import StripTrace
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}

variable {v : I → ℝ} {u : J → ℝ}

/-- Single occupied strip and arbitrary empty gap. An exponent need
not be an integer multiple of the width. Division by the original
trace is done after this inequality. -/
theorem StripTrace.holder (d : StripTrace v u s p) (h : 2 ≤ s)
    (empty : NormAt v s y) (occupied : UnitAt u s x) :
    p ≤ x+(s-1)*y := by
  have hs : 0 < s := by linarith
  rw [← exp_le_exp]
  apply d.series
  intro E F
  let k := 1/s
  have a : 0 ≤ k := by unfold k; positivity
  have b : 0 ≤ 1-k := sub_nonneg.mpr ((div_le_one hs).mpr (by linarith))
  let f := fun i => exp (s*(v i-y))
  let g := fun j => exp (s*(u j-x))
  let w := fun i j => d.left i j * d.right i j
  have t : ∑ i ∈ E, ∑ j ∈ F, w i j * g j ≤ 1 :=
    (columns d.a d.b (fun _ => (exp_pos _).le) E F).trans (occupied F)
  have l : ∑ i ∈ E, ∑ j ∈ F, w i j * f i ≤ 1 :=
    (rows d.a d.b (fun _ => (exp_pos _).le) E F).trans (empty.unit E)
  let L := exp (x+(s-1)*y)
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ F, (k*(w i j * g j)+(1-k)*(w i j * f i))*L := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      refine (mul_le_mul_of_nonneg_left (normalized_pair h x y (u j) (v i))
        (mul_nonneg (d.a.nn i j) (d.b.nn i j))).trans_eq ?_
      unfold L k w f g
      ring
    _ = (k*(∑ i ∈ E, ∑ j ∈ F, w i j * g j) +
        (1-k)*(∑ i ∈ E, ∑ j ∈ F, w i j * f i))*L := by
      simp only [← sum_mul,sum_add_distrib,← mul_sum]
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le (by
      linarith only [mul_le_mul_of_nonneg_left t a,mul_le_mul_of_nonneg_left l b])

/-- A normalization by the physical partition function, allowing the
pressure factor without dividing by the occupied trace. -/
theorem StripTrace.normalized (d : StripTrace v u s p) (h : 2 ≤ s)
    (empty : NormAt v s y) (occupied : UnitAt u s x) :
    p - s*y ≤ x-y := by
  linarith only [d.holder h empty occupied]

end
end YMCS.StripPrice
