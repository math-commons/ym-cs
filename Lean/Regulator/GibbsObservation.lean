import GibbsLower
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}


/-- Conditional resampling also controls tests on the original product.
The cost of revealing independent sheets is local, even for arbitrarily
large physical radii and aspect ratios. -/
theorem observation (t : Controlled A b R P H) (k : ∀ z, 1 ≤ z → z ≤ R → Tight z P)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 1 ≤ R) (hb : 0 ≤ b) (n : 0 ≤ N) (o : I)
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    discrepancy μ R A.proj P h ≤ 4128*exp (-(b*N/4))*cost (A.cell o hb) a := by
  let W := exp (b*N/4)
  let Q := min R W
  let D := exp (-(b*N/4))
  let B := cost (A.cell o hb) a
  have y : 1 ≤ W := one_le_exp (by positivity)
  have u : 1 ≤ Q := le_min r y
  have e : Q ≤ R := min_le_left _ _
  have w : Q ≤ W := min_le_right _ _
  have c : W*exp (-(b*N/2)) = D := by
    unfold W D
    rw [← Real.exp_add]
    congr 1
    ring
  have v : Q^2 ≤ exp (b*N/2) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans u) w 2).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have g := (t Q u e).conditioning s (fun x hx => symm x (grow hx e)) μ dim
    (zero_lt_one.trans_le u) o hb v d p (l.shrink e)
  have m : 0 ≤ B := cost_nn _ p
  have limit : discrepancy μ Q A.proj P h ≤ 32*D*B := by
    refine g.trans (mul_le_mul_of_nonneg_right ?_ m)
    rw [← c]
    linarith only [mul_le_mul_of_nonneg_right w (exp_pos (-(b*N/2))).le]
  rcases le_total R W with f|f
  · rw [show Q = R from min_eq_left f] at limit
    exact limit.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le) m)
  have w₀ : Q = W := min_eq_right f
  have c₀ : 2048/Q = 2048*D := by rw [w₀,div_eq_mul_inv,← Real.exp_neg]
  have full := move_test (H := H) (P := P) (fun z i j => (t z i j).unweighted hb)
    μ dim u e o d p l
  have cut := move_test (H := foldedH A.proj H) (P := lower A.proj P)
    (fun z i j => (t z i j).folded hb s (fun x hx => symm x (grow hx j)) (k z i j))
    μ dim u e (A.proj o) (trace_cont A.proj d) (bundle_nonneg _ p) (s.trace l)
  rw [c₀] at full
  rw [c₀,bundle_total] at cut
  have q := mul_le_mul_of_nonneg_left (budget_floor (A.cell o hb) p)
    (by unfold D; positivity : 0 ≤ 2048*D)
  have x := full.trans q
  have z := cut.trans q
  change |repeatMean μ Q A.proj P h-repeatMean μ R A.proj P h| ≤ 2048*D*B at z
  change discrepancy μ R A.proj P h ≤ 4128*D*B
  rw [abs_sub_comm] at z
  exact (abs_sub_le _ _ _).trans ((add_le_add z
    ((abs_sub_le _ _ _).trans (add_le_add limit x))).trans_eq (by ring))

end YMCS.Gibbs
end
