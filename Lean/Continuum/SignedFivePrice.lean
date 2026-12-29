import SignedFiveUniform
import CloverShellSmoothEmpty
/-! Second differences of the compensated scalar trace control the one-slice comparison. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {i s : ℕ}

def price (β : ℝ) (k : ℤ) (a b w s : ℕ) := Real.exp (penalty β k w s a b)

lemma positive_level (p : 0 ≤ β) (k : ℤ) (N : Shape) :
    (Z N β (k.natAbs:ℤ)).re = (Z N β k).re := by
  have u := signed_limit p (k.natAbs:ℤ) N
  rw [Int.natAbs_natCast] at u
  exact tendsto_nhds_unique u (signed_limit p k N)

lemma price_empty (g : 0 ≤ β) (t : 0 < i) (k : ℤ) (a b d h : ℕ) (e : 1+(2*i+2*i*h) ≤ s) :
    ((2*i:ℕ):ℝ)^h * ‖Unpaired.variation d (fun r => (price β k a b (2*i) r : ℂ)) h s‖ ≤
      2*(d:ℝ)^h := by
  have q := high_empty g t k.natAbs a b d e
  have w : pay β k.natAbs a b (2*i) = fun r => (price β k a b (2*i) r : ℂ) := by
    funext r
    simp only [pay,price,penalty,resizeLog,positive_level g k]
  rwa [w] at q

lemma price_estimates (g : 0 ≤ β) (t : 0 < i) (k : ℤ) (a b d : ℕ)
    (e : 1+6*i ≤ s) :
    let P := price β k a b (2*i)
    let x := (d:ℝ) / ((2*i:ℕ):ℝ)
    |P s| ≤ 2 ∧ |P s - P (s+d)| ≤ 2*x ∧
    |P s - P (s+d) - (P (s+d) - P (s+2*d))| ≤ 2*x^2 := by
  intro P x
  have q := price_empty (s:=s) g t k a b d 0 (by omega)
  have r := price_empty (s:=s) g t k a b d 1 (by omega)
  have u := price_empty (s:=s) g t k a b d 2 (by omega)
  simp only [Unpaired.variation,pow_zero,pow_one,one_mul,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,show s+d+d = s+2*d by omega] at q r u
  refine ⟨q,?_,?_⟩
  · unfold x
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact r
  unfold x
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact u

lemma price_ratio (g : 0 ≤ β) (k : ℤ) (a b w s d : ℕ) :
    let P := price β k a b w
    P s * P (s+2*d) / P (s+d)^2 =
      heatZ β k s a b * heatZ β k (s+2*d) a b / (heatZ β k (s+d) a b)^2 := by
  intro P
  have p (n : ℕ) : P n = heatZ β k n a b /
      Real.exp ((n:ℝ)/w * Real.log (heatZ β k w a b)) := by
    unfold P price penalty resizeLog heatZ
    rw [Real.exp_sub,Real.exp_log (strict_trace _ g k).2]
  rw [p,p,p,div_pow,div_mul_div_comm]
  have j : ∀ v : ℝ, Real.exp ((s:ℝ)/w*v) * Real.exp (((s+2*d:ℕ):ℝ)/w*v) =
      Real.exp (((s+d:ℕ):ℝ)/w*v)^2 := by
    intro v
    rw [← Real.exp_add,sq,← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [j]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
