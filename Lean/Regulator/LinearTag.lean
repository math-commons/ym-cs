import TagMoment

/-!
# A single transported observable

A coefficient of tag degree one in the absolute log is an ordinary
normalized integral at the physical value of t. Its analytic norm will
be estimated before collecting background powers.
-/

namespace YMCS.LinearTag
open MeasureTheory Asymptotics Finset Filter
open scoped Topology
noncomputable section

variable {M : Type*} (n : M → ℕ) (c : M → ℂ)

def one (m : M) := if n m = 1 then c m else 0

theorem small (m : M) : ‖one n c m‖ ≤ ‖c m‖ := by
  unfold one
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem remove (m : M) {z : ℂ} (h : ‖z‖ ≤ 1) :
    ‖z^n m*c m - (0:ℂ)^n m*c m - z*one n c m‖ ≤ ‖z‖^2*‖c m‖ := by
  rcases lt_trichotomy (n m) 1 with l|e|g
  · have t : n m = 0 := by omega
    simp [one,t]
    positivity
  · simp [one,e]
    positivity
  · rw [one,if_neg (by omega),zero_pow (by omega : n m ≠ 0),mul_zero,zero_mul,sub_zero,
        sub_zero,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) h g) (norm_nonneg _)

theorem linear (hc : Summable (fun i => ‖c i‖)) {f : ℂ → ℂ}
    (rep : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun i => z^n i*c i) (f z)) :
    HasDerivAt f (∑' i, one n c i) 0 := by
  have sl : Summable (one n c) := Summable.of_norm_bounded hc (small n c)
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (𝕜 := ℂ) (by decide : 1 < 2))
  apply IsBigO.of_bound (∑' i, ‖c i‖)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have h : ‖z‖ ≤ 1 := (show ‖z‖ < 1 from by simpa [Metric.mem_ball] using hz).le
  have se := ((rep z h).sub (rep 0 (by simp))).sub (sl.hasSum.mul_left z)
  rw [zero_add,smul_eq_mul,norm_pow,mul_comm (∑' i, ‖c i‖)]
  exact se.norm_le_of_bounded (hc.hasSum.mul_left (‖z‖^2)) (fun i => remove n c i h)

open MarkedIntegral
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {W F : Ω → ℂ}

theorem insert (hw : Integrable W ν) (hf : Bounded F)
    (nz : (∫ x, W x ∂ν) ≠ 0) (hc : Summable (fun i => ‖c i‖))
    (rep : ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun i => z^n i*c i) (Complex.log (response ν W F z / ∫ x, W x ∂ν))) :
    HasSum (one n c) (∫ x, TiltProduct.law ν W x * F x ∂ν) := by
  have h : response ν W F 0 / (∫ x, W x ∂ν) = 1 := by rw [unit,div_self nz]
  have d := ((derivative hw hf 0).div_const (∫ x, W x ∂ν)).clog
    (by rw [h]; exact Complex.one_mem_slitPlane)
  have eq := (linear n c hc rep).unique d
  rw [h,div_one,unit] at eq
  simp only [TiltProduct.law,div_mul_eq_mul_div,integral_div]
  rw [← eq]
  exact (Summable.of_norm_bounded hc (small n c)).hasSum

open Vertices CountableRows TagMoment TagStep Occurrence
variable {ι α τ E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq τ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Countable α]
  (V : Input ι α E ℂ) (P : Parameters) (j : τ ↪ ι) (tag : α → Option τ) (v : α → ℂ)

def count (m : α →₀ ℕ) :=
  ∑ a ∈ m.support, if tag a = none then 0 else m a

omit [DecidableEq τ] [Countable α] in
theorem scale (z : ℂ) (m : α →₀ ℕ) :
    power (marked tag v (fun _ => z)) m = z^count tag m * power v m := by
  unfold count power Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases e : tag a <;> simp [marked,e,mul_pow]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (hit : Support V j tag) (hv : ∀ a, ‖v a‖ ≤ 1)
    (i : τ)

def value (m : α →₀ ℕ) :=
  power v m * coeff V P μ (active j {i}) (j i) m

include dim row slack hit hv in
theorem first :
    let ν := Conditioned.product (ι := ι) μ (P.δ/P.t)
    HasSum (one (count tag) (value V P j v μ i))
      (∫ X, TiltProduct.law ν (density V P tag v) X * TagMoment.F V P tag v i X ∂ν) := by
  have hi := (at_tag j {i} i).mpr (mem_singleton_self _)
  let A := active j {i}
  obtain ⟨s,_,e⟩ := coefficients V P μ dim row slack hi
  have abs : Summable (fun m => ‖value V P j v μ i m‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ s
    intro m
    rw [value,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((character v hv).le m)
  let ν := Conditioned.product (ι := ι) μ (P.δ/P.t)
  let W := density V P tag v
  have zero (z : ℂ) : actual V P μ (A.erase (j i)) (marked tag v fun _ => z) =
      ∫ X, W X ∂ν := by
    have g := congrFun (generate V P j tag v row hv μ hit fun _ => z) ∅
    have er : A.erase (j i) = active j ∅ := erase j ∅ (notMem_empty i)
    rw [er]
    simpa only [Z,TiltProduct.gen,tilt,prod_empty,mul_one] using g
  have valid (z : ℂ) (hz : ‖z‖ ≤ 1) (a : α) : ‖marked tag v (fun _ => z) a‖ ≤ 1 := by
    unfold marked
    split
    · exact hv _
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hv a)
  have pos : (∫ X, W X ∂ν) ≠ 0 := by
    rw [← zero 0]
    exact (e _ (valid 0 (by simp))).2.1
  have int : Integrable W ν := by
    by_contra bad
    exact pos (integral_undef bad)
  apply LinearTag.insert _ _ int (finite V P tag v row hv (some i)) pos abs
  intro z hz
  have l : actual V P μ A (marked tag v fun _ => z) =
      response ν W (TagMoment.F V P tag v i) z := by
    have g := congrFun (generate V P j tag v row hv μ hit fun _ => z) {i}
    simpa only [Z,TiltProduct.gen,tilt,prod_singleton,response] using g
  have u := (e _ (valid z hz)).2.2
  rw [zero z,l] at u
  apply u.congr_fun
  intro m
  rw [scale,value,mul_assoc]

end
end YMCS.LinearTag
