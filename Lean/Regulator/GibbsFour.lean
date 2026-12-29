import GibbsVertex
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

lemma four (a : α) (r : 1 ≤ R) (q : R ≤ P.δ/P.t)
    {x y z w : I → E} (hx : x ∈ box I R) (hy : y ∈ box I R)
    (hz : z ∈ box I R) (hw : w ∈ box I R)
    {s t : ℝ} (u : 0 ≤ s) (p : 0 ≤ t)
    (l : ∀ j, |read V R a y j - read V R a x j| ≤ s/R)
    (e : ∀ j, |read V R a z j - read V R a x j| ≤ t/R)
    (m : ∀ j, read V R a w j - read V R a y j = read V R a z j - read V R a x j) :
    |(atom V P v a w - atom V P v a y) - (atom V P v a z - atom V P v a x)| ≤
      price V P v a * s * t := by
  have h := zero_lt_one.trans_le r
  have b := prod_mixed univ (div_nonneg u h.le) (div_nonneg p h.le)
    (read_unit V h a hx) (read_unit V h a hy) (read_unit V h a hz) (read_unit V h a hw) l e m
  rw [card_univ,Fintype.card_fin] at b
  rw [expand_atom V P v h q a hw,expand_atom V P v h q a hy,expand_atom V P v h q a hz,
    expand_atom V P v h q a hx,← mul_sub,← mul_sub,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (degree V P v a r q)
    (show 0 ≤ s/R*(t/R) by positivity)).trans_eq ?_)
  · ring
  · field_simp

variable [LinearOrder I] [NormedSpace ℝ E] {V}

lemma Coordinates.first (c : Coordinates V) (a : α) (r : 1 ≤ R) (q : R ≤ P.δ/P.t)
    {x : I → E} (hx : x ∈ box I R) (i : I) {z : E} (hz : z ∈ closedBall (0:E) R) :
    |atom V P v a (update x i z) - atom V P v a x| ≤
      link V P v i i a * R * dist z (x i) := by
  by_cases e : i ∈ V.S a
  · rw [link,if_pos ⟨e,e⟩]
    have h := zero_lt_one.trans_le r
    have b := prod_diff univ (read_unit V h a hx) (read_unit V h a (inside hx i hz))
      (c.change h a x i z)
    rw [card_univ,Fintype.card_fin] at b
    rw [expand_atom V P v h q a (inside hx i hz),expand_atom V P v h q a hx,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans ?_
    have n : (1:ℝ) ≤ V.d a := by exact_mod_cast V.count a
    have u : (V.d a:ℝ) ≤ (V.d a:ℝ)^2 := by nlinarith
    have t := (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans (degree V P v a r q)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ dist z (x i)/R)).trans_eq
      (by field_simp)
  rw [untouched V P v a e,sub_self,abs_zero,link,if_neg (fun t => e t.1),zero_mul,zero_mul]

lemma Coordinates.second (c : Coordinates V) (a : α) (r : 1 ≤ R) (q : R ≤ P.δ/P.t)
    {x : I → E} (hx : x ∈ box I R) {i j : I} (n : i ≠ j)
    {z w : E} (hz : z ∈ closedBall (0:E) R) (hw : w ∈ closedBall (0:E) R) :
    |(atom V P v a (update (update x j w) i z)-atom V P v a (update x i z)) -
      (atom V P v a (update x j w)-atom V P v a x)| ≤
      link V P v i j a * dist z (x i) * dist w (x j) := by
  unfold link
  split
  · have h := zero_lt_one.trans_le r
    exact four V P v a r q hx (inside hx i hz) (inside hx j hw)
      (inside (inside hx j hw) i hz) dist_nonneg dist_nonneg
      (c.change h a x i z) (c.change h a x j w) (parallelogram V R a x n z w)
  next h =>
    rcases not_and_or.mp h with e | e
    · simp only [untouched V P v a e,sub_self,abs_zero,zero_mul,le_refl]
    rw [update_comm (β := fun _ => E) n.symm w z x]
    simp only [untouched V P v a e,sub_self,abs_zero,zero_mul,le_refl]


lemma Coordinates.bend (c : Coordinates V) (a : α) (r : 1 ≤ R) (q : R ≤ P.δ/P.t)
    {x : I → E} (hx : x ∈ box I R) (i : I)
    {z w : E} (hz : z ∈ closedBall (0:E) R) (hw : w ∈ closedBall (0:E) R) :
    |atom V P v a (update x i z) + atom V P v a (update x i w) -
      2*atom V P v a (update x i (mid w z))| ≤ link V P v i i a * dist z w^2 := by
  by_cases e : i ∈ V.S a
  · rw [link,if_pos ⟨e,e⟩,sq,← mul_assoc,show ∀ a b c : ℝ, a+b-2*c = (a-c)-(c-b) by
      intros; ring]
    have h := zero_lt_one.trans_le r
    have b := inside hx i (mid_mem hz hw)
    exact four V P v a r q (inside hx i hw) b b (inside hx i hz) dist_nonneg dist_nonneg
      (c.half h a x i z w) (c.half h a x i z w) (c.midpoint R a x i z w)
  rw [link,if_neg (fun t => e t.1)]
  simp only [untouched V P v a e,← two_mul,sub_self,abs_zero,zero_mul,le_refl]

end YMCS.Gibbs
end
