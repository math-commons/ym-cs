import JetWordBudget
import LocalJetWeighted

/-!
# Polynomial tails at every fixed order for the physical coefficient array

Apply the word bound to the original, undilated vertices. Uniqueness
identifies its grouped coefficients with those of the physical jet.
No moment-matching or coefficient-comparison hypothesis is used.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows

def radiusCost (P : Parameters) (d : ℕ) :=
  196608 * WordBound.loss d * P.C / P.r

theorem radiusCost_pos (P : Parameters) (d : ℕ) : 0 < radiusCost P d := by
  have h := zero_lt_one.trans_le (WordBound.loss_one d)
  have c := zero_lt_one.trans_le P.hc
  exact div_pos (by positivity) P.rp

variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)
variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Countable α] (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
  {B : Finset ι} {x : ι} (hx : x ∈ B)

include dim row hx

lemma basic_cost :
    let y := jet V P s μ B x
    Summable (fun m => ‖y m‖) ∧ (∑' m, ‖y m‖) ≤ 1 := by
  intro y
  obtain ⟨a,h⟩ := weighted V P s μ dim row hx
  have q (m) : ‖y m‖ ≤ 2 ^ highOrder V m * ‖y m‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have t := Summable.of_nonneg_of_le (fun m => norm_nonneg _) q a
  exact ⟨t,(t.tsum_le_tsum q a).trans h⟩

theorem polynomial_tail (d : ℕ) :
    (∑' m, if d ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) ≤
      (radiusCost P d * P.t)^d := by
  obtain ⟨sym,lim⟩ := basic_cost V P s μ dim row hx
  have easy : (∑' m, if d ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) ≤ 1 := by
    have a (m) : (if d ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) ≤
        ‖jet V P s μ B x m‖ := by split <;> simp
    exact ((Summable.of_nonneg_of_le (fun m => by split <;> simp) a sym).tsum_le_tsum a sym).trans lim
  by_cases hd : d = 0
  · simpa only [hd,pow_zero] using easy
  by_cases h : 1 ≤ radiusCost P d * P.t
  · exact easy.trans (one_le_pow₀ h)
  have w : WordBound.price (twice P s) d = radiusCost P d := by
    simp only [WordBound.price,radiusCost,twice]
    ring
  have iv : 1 ≤ (WordBound.price (twice P s) d * (twice P s).t)⁻¹ := by
    rw [w]
    exact (one_le_inv₀ (mul_pos (radiusCost_pos P d) P.tp)).mpr (le_of_not_ge h)
  have cap : (twice P s).C * (twice P s).δ / (twice P s).r ≤ 1/8 := by
    change 2*P.C * P.δ / P.r ≤ _
    rw [mul_assoc,mul_div_assoc]
    linarith [s.ball]
  obtain ⟨c,sc,cost,witness⟩ := WordBound.budget V (twice P s) μ dim row hx cap
    (Nat.one_le_iff_ne_zero.mpr hd) iv
  have e := WordBound.identify_coeff V.p d iv sc witness sym
    (fun v hv => (realized V P s μ dim row hx v hv).2.2)
  have q := WordBound.tail V.p d iv sc e cost
  rw [inv_inv,w] at q
  exact q

#print axioms polynomial_tail
end YMCS.Curvature.Jet
end
