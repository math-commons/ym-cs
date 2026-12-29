import DepthSymbol
/-! The common pole of the Wilson input and one elimination step cancels
pointwise after expanding the old pole with the box weights. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {p : Mode (fine l M)}

lemma pow_gap {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z^n - 1‖ ≤ n * ‖z-1‖ := by
  rw [← geom_sum_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,hz]

lemma digit_gap (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    1 - digitWeight l M p i ≤ (l.val:ℝ)^2 * Complex.normSq (k p i) := by
  let z := p (Prediction.d (fine l M) i)
  let u := (wave p).R l.val (Prediction.d (fine l M) i)
  have one : ‖z‖ = 1 := p.norm_apply _
  have low : 1 - Complex.normSq u ≤ 2 - 2*u.re := by
    have v := Complex.normSq_nonneg (u-1)
    rw [Complex.normSq_sub,Complex.normSq_one,map_one,mul_one] at v
    linarith only [v]
  have on (j : Fin l.val) :
      2 - 2*(z^j.val).re ≤ (l.val:ℝ)^2 * Complex.normSq (k p i) := by
    have a : Complex.normSq (z^j.val) = 1 := by
      rw [Complex.normSq_eq_norm_sq,norm_pow,one,one_pow,one_pow]
    have v : ‖z^j.val-1‖ ≤ l.val * ‖z-1‖ :=
      (pow_gap one _).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr j.isLt.le) (norm_nonneg _))
    have w := pow_le_pow_left₀ (norm_nonneg _) v 2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,a,Complex.normSq_one,map_one,mul_one,
      mul_pow,← Complex.normSq_eq_norm_sq,one_add_one_eq_two] at w
    exact w
  have b := sum_le_sum (s := univ) fun j _ => on j
  rw [sum_sub_distrib,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,← Complex.re_sum] at b
  have hp : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  have e : u.re = (∑ j : Fin l.val, z^j.val).re / (l.val:ℝ) := by
    change ((∑ j : Fin l.val, z^j.val) / (l.val:ℂ)).re = _
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  apply low.trans
  rw [e]
  field_simp
  linarith only [b]

lemma product_gap {α : Type*} (S : Finset α) (w : α → ℝ)
    (h : ∀ i, 0 ≤ w i) (g : ∀ i, w i ≤ 1) :
    1 - ∏ i ∈ S, w i ≤ ∑ i ∈ S, (1-w i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have x := prod_le_one (s := t) (fun j _ => h j) (fun j _ => g j)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (g i)) (sub_nonneg.mpr x)]

lemma box_gap (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :
    1 - boxWeight l M p ≤ (l.val:ℝ)^2 * momentumSq p := by
  refine (product_gap univ (digitWeight l M p) (digit_nonneg l M p) (digit_le l M p)).trans ?_
  rw [momentumSq,mul_sum]
  exact sum_le_sum fun i _ => digit_gap l M p i

lemma weight_gap {B r h : ℝ} (n : 0 ≤ B) (b : B ≤ r) (c : r ≤ 1)
    (p : B ≤ h) (u : h ≤ 1) : 0 ≤ B - r * B^4 * h ∧ B - r * B^4 * h ≤ 5*B*(1-B) := by
  have w := b.trans c
  have z := n.trans b
  have t := n.trans p
  have l : B^6 ≤ r * B^4 * h := calc
    _ = B * B^4 * B := by ring
    _ ≤ _ := by gcongr
  have k : r*B^4*h ≤ B := (mul_le_of_le_one_right (by positivity) u).trans
    ((mul_le_of_le_one_left (by positivity) c).trans (pow_le_of_le_one n w (by decide)))
  refine ⟨sub_nonneg.mpr k,?_⟩
  have v := mul_nonneg (mul_nonneg n (sq_nonneg (1-B)))
    (show 0 ≤ B^3+2*B^2+3*B+4 by positivity)
  linarith only [v,l]

end
end YMCS.Torus.Schur.Depth
