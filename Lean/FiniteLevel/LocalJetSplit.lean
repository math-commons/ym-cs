import LocalJetSummation
/-!
# Splitting an occurrence series by its high degree
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

variable {M : Type} (d : M → ℕ) (c : M → ℂ)

def layer (n : ℕ) := ∑' m : {m // d m = n}, ‖c m.val‖

def keep (D : ℕ) (m : M) : ℝ := if D ≤ d m then ‖c m‖*(2:ℝ)⁻¹ ^ d m else 0

set_option maxHeartbeats 600000 in
theorem split_tail (s : Summable (fun m => ‖c m‖)) (D : ℕ) :
    (∑' m, keep d c D m) = ∑' n, (if D ≤ n then layer d c n else 0)*(2:ℝ)⁻¹ ^ n := by
  have h : Summable (keep d c D) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) s
    · unfold keep
      split <;> positivity
    unfold keep
    split
    · exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    exact norm_nonneg _
  let e := Equiv.sigmaFiberEquiv d
  have j := e.summable_iff.mpr h
  rw [← e.tsum_eq (keep d c D)]
  refine j.tsum_sigma.trans ?_
  apply tsum_congr
  intro n
  by_cases a : D ≤ n
  · rw [if_pos a,layer,← tsum_mul_right]
    refine tsum_congr fun m => ?_
    change keep d c D m.val = _
    rw [keep,m.property,if_pos a]
  rw [if_neg a,zero_mul]
  change (∑' m : {m // d m = n}, keep d c D m.val) = 0
  have z : (fun m : {m // d m = n} => keep d c D m.val) = fun _ => 0 := by
    funext m
    rw [keep,m.property,if_neg a]
  rw [z,tsum_zero]

theorem cap {A t : ℝ} {D K : ℕ} (p : 0 ≤ A) (q : 0 ≤ t)
    (s : Summable (fun m => ‖c m‖)) (v : (∑' m, ‖c m‖) ≤ 1)
    (h : ∀ n, D ≤ n → layer d c n ≤ (A * t * (n:ℝ)^K)^n) :
    (∑' m, keep d c D m) ≤ reserve A K D * t^D := by
  have b (n : ℕ) : 0 ≤ layer d c n := tsum_nonneg fun _ => norm_nonneg _
  have w (n : ℕ) : layer d c n ≤ 1 := by
    exact (Summable.tsum_subtype_le (fun m => ‖c m‖) {m | d m = n}
      (fun _ => norm_nonneg _) s).trans v
  rw [split_tail d c s]
  exact (sum_higher p q b w h).2

#print axioms split_tail
#print axioms cap

end YMCS.Curvature.Jet
