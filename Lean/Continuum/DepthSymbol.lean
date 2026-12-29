import DepthParseval
/-! Uniform one-step bounds for the actual four-digit symbol. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {p : Mode (fine l M)}

lemma normSq_nat (n : ℕ) : Complex.normSq (n : ℂ) = (n:ℝ)^2 := by
  rw [Complex.normSq_eq_norm_sq,Complex.norm_natCast]

lemma digit_nonneg (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    0 ≤ digitWeight l M p i := Complex.normSq_nonneg _

lemma digit_le (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    digitWeight l M p i ≤ 1 := by
  let z := p (Prediction.d (fine l M) i)
  have z1 : ‖z‖ = 1 := p.norm_apply _
  have s : ‖∑ j : Fin l.val, z^j.val‖ ≤ (l.val:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow,z1]
  have v : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  rw [digitWeight,Wave.R,Complex.normSq_eq_norm_sq,norm_div,Complex.norm_natCast]
  exact pow_le_one₀ (by positivity) ((div_le_one v).mpr s)

lemma box_nonneg (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :
    0 ≤ boxWeight l M p := prod_nonneg fun _ _ => digit_nonneg _ _ _ _

lemma box_digit (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    boxWeight l M p ≤ digitWeight l M p i := by
  rw [boxWeight,← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (digit_nonneg _ _ _ _)
    (prod_le_one (fun _ _ => digit_nonneg _ _ _ _) (fun _ _ => digit_le _ _ _ _))

lemma box_le (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :
    boxWeight l M p ≤ 1 := (box_digit l M p 0).trans (digit_le _ _ _ _)

lemma symbol_exact (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    Complex.normSq (symbol l M p i) =
      digitWeight l M p i * (boxWeight l M p)^4 / (l.val:ℝ)^2 := by
  have t (x : Site (fine l M)) :
      (wave p).R l.val (-x) = conj ((wave p).R l.val x) := by
    rw [Wave.R,Wave.R,map_div₀,map_sum,map_natCast]
    simp only [wave,map_pow,inv_char]
  rw [symbol,Complex.normSq_div,normSq_nat,Cells.factor,map_mul,Wave.A,map_pow,map_prod]
  simp only [t,map_mul,Complex.normSq_conj,digitWeight,boxWeight,prod_mul_distrib]
  ring

theorem symbol_bound (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    Complex.normSq (symbol l M p i) ≤ boxWeight l M p / (l.val:ℝ)^2 := by
  rw [symbol_exact]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (pow_nonneg (box_nonneg _ _ _) 4) (digit_le _ _ _ _)).trans
      (pow_le_of_le_one (box_nonneg _ _ _) (box_le _ _ _) (by decide))) (sq_nonneg _)

theorem sum_symbol (l : ℕ+) (q : Mode M) (i : Axis) :
    ∑ p ∈ fiber l q, Complex.normSq (symbol l M p i) ≤ 1 / (l.val:ℝ)^2 := by
  refine (sum_le_sum (fun p _ => symbol_bound l M p i)).trans ?_
  rw [← sum_div,sum_box]

lemma momentum_digit (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) :
    Complex.normSq (k (foldMode l M p) i) =
      digitWeight l M p i * (l.val:ℝ)^2 * Complex.normSq (k p i) := by
  let z := p (Prediction.d (fine l M) i)
  have geo : (wave p).R l.val (Prediction.d (fine l M) i) * l.val * (z-1) =
      z ^ l.val - 1 := by
    have nz : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.pos.ne'
    rw [Wave.R,div_mul_cancel₀ _ nz,Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul z _
  rw [k,diffSymbol,folded,← geo,map_mul,map_mul,normSq_nat]
  rfl

theorem momentum_compare (f : p ∈ fiber l q) :
    boxWeight l M p * ((l.val:ℝ)^2 * momentumSq p) ≤ momentumSq q ∧
      momentumSq q ≤ (l.val:ℝ)^2 * momentumSq p := by
  rw [← (mem_filter.mp f).2,momentumSq,momentumSq,← mul_assoc,mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [momentum_digit]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (box_digit _ _ _ _) (sq_nonneg _))
      (Complex.normSq_nonneg _)
  refine sum_le_sum fun i _ => ?_
  rw [momentum_digit]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (digit_le _ _ _ _))
    (Complex.normSq_nonneg _)

end
end YMCS.Torus.Schur.Depth
