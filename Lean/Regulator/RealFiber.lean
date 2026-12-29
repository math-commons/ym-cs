import DigitBounds

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


open Real

/-- Real positive fiber sums. A zero input frequency is immaterial
in the estimates below, where the output is nonzero. -/
def mass (l : ℕ+) (q : Mode M) (i : Axis) :=
  ∑ p ∈ fiber l q, Complex.normSq (symbol l M p i)

def initial (l : ℕ+) (q : Mode M) (i : Axis) :=
  ∑ p ∈ fiber l q, Complex.normSq (symbol l M p i) / momentumSq p

lemma noise_real (l : ℕ+) (q : Mode M) (i : Axis) :
    noise l q i = (mass l q i : ℂ) := by
  simp [noise,terms,mass,Complex.mul_conj]

lemma bare_real (l : ℕ+) (q : Mode M) (i : Axis) :
    Cells.bare l q i = (initial l q i : ℂ) := by
  simp [Cells.bare,terms,initial,laplacian,Complex.mul_conj,div_eq_mul_inv]

lemma mass_nonneg (l : ℕ+) (q : Mode M) (i : Axis) :
    0 ≤ mass l q i := sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma mass_cap (l : ℕ+) (q : Mode M) (i : Axis) :
    mass l q i * l.val^2 ≤ 27 * IntervalSymbol.A^2 := by
  have pos : 0 < (l.val:ℝ) := by exact_mod_cast l.property
  rw [← le_div_iff₀ (by positivity : 0 < (l.val:ℝ)^2),← abs_of_nonneg (mass_nonneg _ _ _),
    ← Real.norm_eq_abs,← Complex.norm_real,← noise_real,noise,terms]
  simp only [mul_one]
  exact noise_mesh _ _ _

lemma noise_cap (d : ℕ) (a : ℕ → ℕ+) (ha : ∀ j ∈ range d, (2:ℝ)^j ≤ (a j).val)
    (q : Mode M) (i : Axis) : ∑ j ∈ range d, mass (a j) q i ≤ 36 * IntervalSymbol.A^2 := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp only [← noise_real,noise_eq]
  exact IntervalSymbol.noises d (fun j => (a j).val) (fun j => actual (a j) q) ha i

lemma initial_cap (l : ℕ+) (q : Mode M) (i : Axis) :
    initial l q i * momentumSq q ≤ 27 * IntervalSymbol.A^2 := by
  refine le_trans ?_ (mass_cap l q i)
  rw [initial,mass,sum_mul,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  by_cases h : p = 0
  · subst p
    simp [momentumSq,zero_k]
  rw [div_le_iff₀ (momentum_pos h),← (mem_filter.mp hp).2]
  exact coarse_small p

def bottom : ℝ := (1/2:ℝ)^26 / 4
lemma bottom_pos : 0 < bottom := by norm_num [bottom]

lemma initial_floor (l : ℕ+) {q : Mode M} (hq : q ≠ 0) (i : Axis) :
    bottom ≤ initial l q i * momentumSq q := by
  obtain ⟨p,hp,small⟩ := principal_mode l q
  have np : p ≠ 0 := by
    intro h
    exact hq ((mem_filter.mp hp).2.symm.trans (by rw [h,fold_zero]))
  have t := principal_large p small
  rw [(mem_filter.mp hp).2] at t
  have lo := principal_symbol p small i
  rw [initial]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (single_le_sum
    (f := fun p => Complex.normSq (symbol l M p i) / momentumSq p)
    (fun p _ => div_nonneg (Complex.normSq_nonneg _) (sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _)) hp) (momentum_pos hq).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (momentum_pos np)]
  have e := mul_le_mul_of_nonneg_right lo (momentum_pos np).le
  have f := mul_le_mul_of_nonneg_left t (Complex.normSq_nonneg (symbol l M p i))
  unfold bottom
  linarith

end
end YMCS.Torus.Schur
