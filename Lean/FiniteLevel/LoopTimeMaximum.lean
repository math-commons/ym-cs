import LoopTimeChannels
/-!
# Weighted endpoint comparison for a finite convex recurrence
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

lemma midpoint_maximum (f : ℕ → ℝ) {B : ℝ} {n : ℕ}
    (a : f 0 ≤ B) (b : f n ≤ B)
    (v : ∀ k : ℕ, k+2 ≤ n → 2 * f (k+1) ≤ f k + f (k+2)) :
    ∀ j, j ≤ n → f j ≤ B := by
  induction n generalizing B with
  | zero =>
    intro j h
    rwa [show j = 0 by omega]
  | succ n ih =>
    have u (k : ℕ) (p : k+2 ≤ n) := v k (by omega)
    have m : f n ≤ B := by
      by_contra! e
      have g := ih (a.trans e.le) le_rfl u
      cases n with
      | zero => exact e.not_ge a
      | succ n => linarith only [g n (by omega),v n (by omega),e,b]
    intro j p
    rcases p.eq_or_lt with rfl|r
    · exact b
    exact ih a m u _ (by omega)

lemma weighted_maximum (f : ℕ → ℝ) {B ρ : ℝ} {n : ℕ} (p : 0 < ρ)
    (a : f 0 ≤ B) (b : f n ≤ B * ρ^n)
    (v : ∀ k : ℕ, k+2 ≤ n → 2 * ρ * f (k+1) ≤ ρ^2 * f k + f (k+2)) :
    ∀ j, j ≤ n → f j ≤ B * ρ^j := by
  let g := fun j => f j / ρ^j
  have e : g 0 ≤ B := by simpa only [g,pow_zero,div_one] using a
  have d := (div_le_iff₀ (pow_pos p n)).mpr b
  have u (k : ℕ) (h : k+2 ≤ n) : 2 * g (k+1) ≤ g k + g (k+2) := by
    unfold g
    apply (mul_le_mul_iff_right₀ (pow_pos p (k+2))).mp
    have l : ρ^(k+2) * (f k / ρ^k) = ρ^2 * f k := by
      rw [pow_add,mul_comm (ρ^k),mul_assoc,mul_div_cancel₀ _ (pow_pos p _).ne']
    have r : ρ^(k+2) * (f (k+1) / ρ^(k+1)) = ρ * f (k+1) := by
      rw [pow_succ ρ (k+1),mul_comm (ρ^(k+1)),mul_assoc,mul_div_cancel₀ _ (pow_pos p _).ne']
    rw [mul_add,l,mul_div_cancel₀ _ (pow_pos p _).ne',mul_left_comm,r,← mul_assoc]
    exact v k h
  intro j h
  exact (div_le_iff₀ (pow_pos p j)).mp (midpoint_maximum g e d u j h)

def secondDifference (f : ℕ → ℝ) (n : ℕ) :=
  (f n - f (n+1)) - (f (n+1) - f (n+2))

lemma three_point {F : Fin 3 → Fin 3 → ℂ} (p : LinkRP.formPositive F) (ρ : ℝ) :
    0 ≤ ρ^2 * (F 0 0).re + (ρ+1)^2 * (F 1 1).re + (F 2 2).re -
      ρ*(ρ+1)*((F 0 1).re+(F 1 0).re) + ρ*((F 0 2).re+(F 2 0).re) -
      (ρ+1)*((F 1 2).re+(F 2 1).re) := by
  have h := (Complex.nonneg_iff.mp (p ![ρ,-(ρ+1),1])).1
  refine h.trans_eq ?_
  simp [Fin.sum_univ_three]
  ring

#print axioms midpoint_maximum
#print axioms weighted_maximum
#print axioms three_point

end YMCS.Torus.WilsonLoop.Time
