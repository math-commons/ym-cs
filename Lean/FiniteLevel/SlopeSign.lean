import SlopeBox
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Sign of the integrated parity-odd Wilson bubble

The Jacobian changes sign. Add a divergence with zero flux through the
Brillouin cube. In the three cosine variables the corrected numerator
has a strictly negative Bernstein bound. This gives the sign without
assuming an evaluation of the degree integral.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset
namespace YMCS.Terminal.Band.SlopeSign

def den (x y z : ℝ) := 7 - 4*(x+y+z) + 2*(x*y+y*z+z*x)
def num (x y z : ℝ) := 2*x*y*z - x*y - y*z - z*x
def amp (y z : ℝ) := 3+y+z-y*z
def correction (x y z : ℝ) :=
  amp y z * ((7-4*(y+z)+2*y*z)*x - (4-2*(y+z)))

/- The 27 products use the degree-two basis (1+x)², (1+x)(1-x), (1-x)²
in each variable. Lean checks both the identity and all coefficient signs. -/
set_option maxHeartbeats 4500000 in
lemma certificate {x y z : ℝ} (ax : -1 ≤ x) (bx : x ≤ 1)
    (ay : -1 ≤ y) (by' : y ≤ 1) (az : -1 ≤ z) (bz : z ≤ 1) :
    16*num x y z + correction x y z + correction y z x + correction z x y ≤ -1 := by
  have x₀ : 0 ≤ 1+x := by linarith
  have x₁ : 0 ≤ 1-x := by linarith
  have y₀ : 0 ≤ 1+y := by linarith
  have y₁ : 0 ≤ 1-y := by linarith
  have z₀ : 0 ≤ 1+z := by linarith
  have z₁ : 0 ≤ 1-z := by linarith
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 64)
  suffices e : 0 ≤
    3*(1+x)^2*(1+y)^2*(1+z)^2 +
    14*(1+x)^2*(1+y)^2*(1+z)*(1-z) +
    11*(1+x)^2*(1+y)^2*(1-z)^2 +
    14*(1+x)^2*(1+y)*(1-y)*(1+z)^2 +
    16*(1+x)^2*(1+y)*(1-y)*(1+z)*(1-z) +
    2*(1+x)^2*(1+y)*(1-y)*(1-z)^2 +
    11*(1+x)^2*(1-y)^2*(1+z)^2 +
    2*(1+x)^2*(1-y)^2*(1+z)*(1-z) +
    23*(1+x)^2*(1-y)^2*(1-z)^2 +
    14*(1+x)*(1-x)*(1+y)^2*(1+z)^2 +
    16*(1+x)*(1-x)*(1+y)^2*(1+z)*(1-z) +
    2*(1+x)*(1-x)*(1+y)^2*(1-z)^2 +
    16*(1+x)*(1-x)*(1+y)*(1-y)*(1+z)^2 +
    376*(1+x)*(1-x)*(1+y)*(1-y)*(1+z)*(1-z) +
    296*(1+x)*(1-x)*(1+y)*(1-y)*(1-z)^2 +
    2*(1+x)*(1-x)*(1-y)^2*(1+z)^2 +
    296*(1+x)*(1-x)*(1-y)^2*(1+z)*(1-z) +
    230*(1+x)*(1-x)*(1-y)^2*(1-z)^2 +
    11*(1-x)^2*(1+y)^2*(1+z)^2 +
    2*(1-x)^2*(1+y)^2*(1+z)*(1-z) +
    23*(1-x)^2*(1+y)^2*(1-z)^2 +
    2*(1-x)^2*(1+y)*(1-y)*(1+z)^2 +
    296*(1-x)^2*(1+y)*(1-y)*(1+z)*(1-z) +
    230*(1-x)^2*(1+y)*(1-y)*(1-z)^2 +
    23*(1-x)^2*(1-y)^2*(1+z)^2 +
    230*(1-x)^2*(1-y)^2*(1+z)*(1-z) +
    79*(1-x)^2*(1-y)^2*(1-z)^2 by
    apply le_of_le_of_eq e
    unfold num correction amp
    ring
  positivity

def mass (q : Triple) := den (cos (q 0)) (cos (q 1)) (cos (q 2))

lemma mass_eq (q : Triple) : mass q = mag (even q) (sine q) := by
  unfold mass den mag even sine
  linarith only [sin_sq_add_cos_sq (q 0),sin_sq_add_cos_sq (q 1),sin_sq_add_cos_sq (q 2)]

lemma mass_pos (q : Triple) : 0 < mass q := by
  rw [mass_eq]
  exact zero_lt_one.trans_le (gap q)

lemma radial_eq (q : Triple) :
    radial q = num (cos (q 0)) (cos (q 1)) (cos (q 2)) / mass q ^ 2 := by
  rw [mass_eq, radial]
  congr 1
  simp only [jac, even, sine, cosine, num, Real.sin_sq]
  ring

def flux (i : Fin 3) (q : Triple) : ℝ :=
  sin (q i) * amp (cos (q (i+1))) (cos (q (i+2))) / mass q

def term (i : Fin 3) (q : Triple) : ℝ :=
  correction (cos (q i)) (cos (q (i+1))) (cos (q (i+2))) / mass q ^ 2

lemma corrected_neg (q : Triple) : 16 * radial q + ∑ i, term i q < 0 := by
  have neg := (certificate (neg_one_le_cos (q 0)) (cos_le_one _)
    (neg_one_le_cos (q 1)) (cos_le_one _) (neg_one_le_cos (q 2)) (cos_le_one _)).trans_lt
      (by norm_num : (-1:ℝ) < 0)
  rw [radial_eq, Fin.sum_univ_three]
  simp only [term, ← mul_div_assoc, ← add_div]
  apply div_neg_of_neg_of_pos _ (pow_pos (mass_pos q) 2)
  simpa only [add_assoc] using! neg
lemma mass_cyclic (q : Triple) (i : Fin 3) :
    mass q = den (cos (q i)) (cos (q (i+1))) (cos (q (i+2))) := by
  fin_cases i
  · rfl
  · change mass q = den (cos (q 1)) (cos (q 2)) (cos (q 0))
    unfold mass den
    ring
  · change mass q = den (cos (q 2)) (cos (q 0)) (cos (q 1))
    unfold mass den
    ring

lemma flux_diff (i : Fin 3) : Differentiable ℝ (flux i) := by
  have m : Differentiable ℝ mass := by unfold mass den; fun_prop
  have n : Differentiable ℝ (fun q : Triple =>
      sin (q i) * amp (cos (q (i+1))) (cos (q (i+2)))) := by unfold amp; fun_prop
  unfold flux
  simp only [div_eq_mul_inv]
  exact n.mul (m.inv fun q => (mass_pos q).ne')

lemma partial_aux (s y z : ℝ) (pos : 0 < den (cos s) y z) :
    HasDerivAt (fun t => sin (s+t)*amp y z / den (cos (s+t)) y z)
      (correction (cos s) y z / den (cos s) y z ^ 2) 0 := by
  let A := 7 - 4*(y+z) + 2*y*z
  let B := 4 - 2*(y+z)
  have de (x : ℝ) : den x y z = A - B*x := by unfold den A B; ring
  have h : HasDerivAt (fun t : ℝ => s+t) 1 0 := (hasDerivAt_id' _).const_add _
  have hd : HasDerivAt (fun t => den (cos (s+t)) y z) (B*sin s) 0 := by
    simp_rw [de]
    simpa using ((h.cos.const_mul B).const_sub A)
  have hn : HasDerivAt (fun t => sin (s+t)*amp y z) (cos s*amp y z) 0 := by
    simpa using h.sin.mul_const (amp y z)
  have e : (cos s * amp y z * den (cos s) y z - sin s * amp y z * (B*sin s)) =
      correction (cos s) y z := by
    rw [de]
    change _ = amp y z * (A * cos s - B)
    linear_combination (-B * amp y z) * sin_sq_add_cos_sq s
  have u := hn.div hd (by simpa using pos.ne')
  simpa only [Pi.div_def, add_zero, e] using u

lemma partial_flux (i : Fin 3) (q : Triple) :
    fderiv ℝ (flux i) q (Pi.single i 1) = term i q := by
  let v : Triple := Pi.single i 1
  let path := fun t : ℝ => q + t • v
  have p : HasDerivAt path v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  have e : path 0 = q := by simp [path]
  have d := ((flux_diff i) (path 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) p
  rw [e] at d
  apply d.unique
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have line : flux i ∘ path =
      fun t => sin (q i + t) * amp (cos (q (i+1))) (cos (q (i+2))) /
        den (cos (q i + t)) (cos (q (i+1))) (cos (q (i+2))) := by
    funext t
    rw [Function.comp_apply, flux, mass_cyclic _ i]
    simp [path, v, h1, h2]
  rw [line, term, mass_cyclic _ i]
  exact partial_aux _ _ _ (by rw [← mass_cyclic]; exact mass_pos _)

lemma term_sum_continuous : Continuous (fun q => ∑ i, term i q) := by
  apply continuous_finsetSum
  intro i _
  exact Continuous.div (by unfold correction amp; fun_prop)
    (by unfold mass den; fun_prop) (fun q => (pow_pos (mass_pos q) 2).ne')

lemma zero_flux : (∫ q, (∑ i, term i q) ∂measureBox) = 0 := by
  have e : (fun q : Triple => ∑ i, fderiv ℝ (flux i) q (Pi.single i 1)) =
      fun q => ∑ i, term i q := by simp only [partial_flux]
  have a := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (fun _ => -π) (fun _ => π) (fun _ => neg_le_self pi_pos.le) flux
    (fun i => fderiv ℝ (flux i)) ∅ Set.countable_empty
    (fun i => (flux_diff i).continuous.continuousOn)
    (fun x _ i => ((flux_diff i) x).hasFDerivAt)
    (by rw [e]; exact term_sum_continuous.integrableOn_Icc)
  rw [e] at a
  refine a.trans (sum_eq_zero fun i _ => ?_)
  simp [flux]

lemma radial_continuous : Continuous radial := by
  have e : radial = fun q => num (cos (q 0)) (cos (q 1)) (cos (q 2)) / mass q ^ 2 :=
    funext radial_eq
  rw [e]
  exact Continuous.div (by unfold num; fun_prop)
    (by unfold mass den; fun_prop) (fun q => (pow_pos (mass_pos q) 2).ne')

/-- Strict sign of the unnormalized degree integral, with no degree hypothesis. -/
theorem radial_integral_neg : (∫ q, radial q ∂measureBox) < 0 := by
  have hr : Integrable radial measureBox := radial_continuous.integrableOn_Icc
  have ht : Integrable (fun q => ∑ i, term i q) measureBox :=
    term_sum_continuous.integrableOn_Icc
  let F := fun q => -(16 * radial q + ∑ i, term i q)
  have hf (q) : 0 < F q := neg_pos.mpr (corrected_neg q)
  have hs : Function.support F = Set.univ :=
    Set.eq_univ_of_forall (fun q => (hf q).ne')
  have hi : Integrable F measureBox := ((hr.const_mul 16).add ht).neg
  have hp : 0 < ∫ q, F q ∂measureBox := by
    rw [integral_pos_iff_support_of_nonneg (fun q => (hf q).le) hi, hs,
      measureBox, Measure.restrict_apply_univ, box, Real.volume_Icc_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      (ENNReal.ofReal_pos.mpr (by linarith [pi_pos])).ne')
  unfold F at hp
  rw [integral_neg, integral_add (hr.const_mul 16) ht, integral_const_mul, zero_flux] at hp
  linarith

/-- The normalized alternating derivative of the spin bubble. -/
def slope : ℝ := -4 * (∫ q, radial q ∂measureBox) / (2 * π)^3

theorem slope_pos : 0 < slope :=
  div_pos (mul_pos_of_neg_of_neg (by norm_num) radial_integral_neg) (by positivity)

theorem bubble_eq : polar (band measureBox) / factor = (slope : ℂ) := by
  rw [integral_polar _ point_mem, slope, factor]
  push_cast
  ring

/-- Passing to a specified Hessian requires transversality and the
distinct-axis identification, but no geometric integral as an input. -/
theorem slope_of_transverse (T : Tensor) (h : Transverse T)
    (e : ∀ i k j, i ≠ k → k ≠ j → i ≠ j → T i k j = band measureBox i k j / factor) :
    T 0 1 2 = (slope : ℂ) := by
  rw [← h.fundamental, ← bubble_eq]
  unfold polar
  rw [e 0 1 2 (by decide) (by decide) (by decide),e 0 2 1 (by decide) (by decide) (by decide),
      e 1 2 0 (by decide) (by decide) (by decide),e 1 0 2 (by decide) (by decide) (by decide),
      e 2 0 1 (by decide) (by decide) (by decide),e 2 1 0 (by decide) (by decide) (by decide)]
  ring

#print axioms radial_integral_neg
#print axioms slope_pos
#print axioms bubble_eq
#print axioms slope_of_transverse

end YMCS.Terminal.Band.SlopeSign
end
