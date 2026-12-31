import JetPairLayer
import JetScaleFactor

/-!
# A mesh-independent estimate for the newly produced pair increments

The inputs are one-body chart sizes, their anchor separation and
physical running couplings. There is no hypothesis on a mixed
Taylor coefficient or on the error after subtraction.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.PairStep
open YMCS.Curvature YMCS.Curvature.Scales

variable {k : ℤ} {J : ℕ} {x : ℕ → ℝ} {z c K δ : ℝ}
  {T : Fin J → PairStep k}

/-- The natural units for each insertion are d³ times a clover density.
The rate refers to the actual anchored chart, in coarse lattice units. -/
structure Physical (T : Fin J → PairStep k) (x : ℕ → ℝ) (z c K δ : ℝ) : Prop where
  steps : Cascade J x
  spacing : ∀ i : Fin J, x i = z * (T i).output
  distance : ∀ i : Fin J, c * x i ≤ (T i).separation
  width : ∀ i, δ ≤ (T i).p.ε
  size : ∀ i : Fin J, ∀ a, (T i).w a ≤ K * (T i).output * x i ^ 3

def budget (c K δ : ℝ) (R : ℕ) :=
  K^2 * powerPrice δ (2*(2+R)) * Scales.reserve c (5-R)

lemma budget_nonneg (hc : 0 < c) (hd : 0 < δ) (R : ℕ) : 0 ≤ budget c K δ R :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (powerPrice_pos hd _).le) (reserve_nonneg hc _)

/-- The same prefixes work for all the truncations here, including
degree four (bounded), six (linear), and eight (quadratic in d). -/
theorem multiscale (h : Physical T x z c K δ) (hd : 0 < δ) (hc : 0 < c) (hz : 0 ≤ z) :
    ∃ L : Fin J → ℕ → ℂ, (∀ i, (T i).Below (L i)) ∧
    ∀ R : ℕ, R ≤ 5 →
      (∑ i, ‖(T i).value - L i (2*(2+R))‖) ≤ budget c K δ R * z^R := by
  choose L a b using fun i => (T i).expansion
  refine ⟨L,a,fun R hR => ?_⟩
  let u := K^2 * powerPrice δ (2*(2+R)) * z^R
  have nn : 0 ≤ u := mul_nonneg (mul_nonneg (sq_nonneg _) (powerPrice_pos hd _).le)
    (pow_nonneg hz _)
  have absum := mul_le_mul_of_nonneg_left (fin_scales h.steps hc (5-R)) nn
  rw [mul_sum] at absum
  refine le_trans (sum_le_sum fun i _ => (b i _).trans ?_) (absum.trans_eq ?_)
  · refine payment (T i).pos (T i).scale (h.spacing i) hd (h.width i)
      2 R (5-R+1) (T i).wp'.le ?_ (h.distance i)
    rw [show 5-R+1+R = 6 by omega]
    have hh := mul_le_mul (h.size i 0) (h.size i 1) ((T i).wp 1).le
      (((T i).wp 0).le.trans (h.size i 0))
    exact hh.trans_eq (by ring)
  · unfold u budget
    ring

#print axioms multiscale
end YMCS.Marked.XJ.Match.Compatible.PairStep
end
