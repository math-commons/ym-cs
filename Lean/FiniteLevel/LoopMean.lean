import LoopMoves
/-!
# Mean-square stability under many bounded spatial edits in the uncut theory
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap

variable {L m : ℕ} {A B : Spatial N}


lemma Moves.mean (q : Moves A B L m) {l : ℕ} {β : ℝ} (a : Ready N β l 0 0) :
    ‖expectation β l (fun U => (↑(‖B.value U - A.value U‖^2) : ℂ))‖ ≤
      (m:ℝ)^2 * (2 * motion β L) := by
  obtain ⟨d,e⟩ := even_time a.even
  let μ : Measure (Plane.Links N) := marginal e l β a.even a.beta.le
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let f (X : Plane.Links N) := ‖B.eval X - A.eval X‖^2
  let g (j : ℕ) (X : Plane.Links N) := 2 * (1 - ((q.localLoop j).eval X).re)
  have cf : Continuous f := (B.cont.sub A.cont).norm.pow 2
  have cg (j) : Continuous (g j) :=
    continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp (q.localLoop j).cont))
  have h : ∀ X, f X ≤ m * ∑ j ∈ range m, g j X :=
    fun X => q.pointwise (Spatial.fill X)
  have eq : expectation β l (fun U => (↑(‖B.value U - A.value U‖^2) : ℂ)) =
      (↑(∫ X, f X ∂μ) : ℂ) := by
    have t := marginal_eq e l β a.even a.beta.le (f:=fun X => (f X : ℂ))
      (Complex.continuous_ofReal.comp cf)
    rw [integral_complex_ofReal] at t
    simpa only [f,μ,B.actual,A.actual] using t
  have z : 0 ≤ ∫ X, f X ∂μ := integral_nonneg fun X => sq_nonneg _
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z]
  have cs : Continuous (fun X => ∑ j ∈ range m, g j X) :=
    continuous_finsetSum _ (fun j _ => cg j)
  refine (integral_mono
    (cf.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul cs).integrable_of_hasCompactSupport (.of_compactSpace _)) h).trans ?_
  simp only [Pi.mul_apply]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ =>
    (cg j).integrable_of_hasCompactSupport (.of_compactSpace _))]
  have k : (∑ j ∈ range m, ∫ X, g j X ∂μ) ≤ ∑ _ ∈ range m, 2 * motion β L :=
    sum_le_sum fun j s => defect_integral d e l a (q.localLoop j)
      (q.balanced j (mem_range.mp s)) (q.short j (mem_range.mp s))
  rw [sum_const,card_range,nsmul_eq_mul] at k
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)

lemma motion_price (L : ℕ) {β : ℝ} (a : 1 < β) (b : 1 ≤ Real.log β)
    (s : 3 * Real.exp (-request 0 β) ≤ 1/2) :
    motion β L ≤ (400*(L:ℝ)^4 + 24*(2^L+1)) * (Real.log β / β) := by
  have t : 0 < β := zero_lt_one.trans a
  have u := numeric 0 t (by norm_num : (0:ℝ) ≤ 1) s
  rw [pow_zero,pow_zero,mul_one,mul_one] at u
  have h : 6/β^2 ≤ 6*(Real.log β / β) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) t]
    have v := mul_le_mul_of_nonneg_right b t.le
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ Real.log β * β by linarith) t.le]
  have x := mul_le_mul_of_nonneg_right (u.trans h) (by positivity : 0 ≤ (2:ℝ)^L+1)
  norm_num [motion,radiusAt]
  rw [mul_div_assoc]
  linarith only [x]

#print axioms Moves.mean
#print axioms motion_price

end YMCS.Torus.WilsonLoop
