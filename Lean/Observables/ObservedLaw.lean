import CrossLocalRate

/-!
# The actual observed complex density at a fixed mesh

Keep the unrestricted member of each forward history, identify it
independently of the cuts, and contract the signed L¹ distance through
all subsequent observation steps.
-/

set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Cells Comparison Real

variable {M N : Shape} {l : ℕ+} {k : ℤ} {n j : ℕ} {F τ a V : ℝ}

/-- The last mesh has coupling F. At depth n the actual input has been
refined by l^n and has coupling F*l^n. -/
def observed (l : ℕ+) (τ : ℝ) (k : ℤ) : ℕ → ℝ → (M : Shape) → Laws M
  | 0, F, M => Laws.start M F k
  | n+1, F, M => (observed l τ k n (l.val*F) (fine l M)).out (Cut.whole l M)
      (show 0 ≤ max (F/τ) 0 from le_max_right _ _)

theorem observed_identify {r ρ : ℝ} {W : Laws N} {I J : Laws M}
    (v : Forest.ForwardHistory l τ r ρ k n F W I J) : I = observed l τ k n F M := by
  induction v with
  | bare => rfl
  | @next n N M F s W I J prev Q hs eq _ ih =>
    subst s
    simp only [observed,← ih,max_eq_left hs]

abbrev DensitySpace (M : Shape) := MeasureTheory.Lp ℂ 1 (prior M)

def asDensity (I : Laws M) : DensitySpace M := I.ia.toL1 I.a

def observedDensity (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (F : ℝ) (M : Shape) :=
  let I := observed l τ k n F M
  I.trace⁻¹ • asDensity I

def scaled (z : ℂ) (I : Laws M) : Laws M :=
  { I with a := fun U => z * I.a U, ia := I.ia.const_mul z }

lemma density_mass (I : Laws M) : ‖asDensity I‖ = I.mass := by
  rw [asDensity,L1.norm_eq_integral_norm]
  exact integral_congr_ae (I.ia.coeFn_toL1.mono fun _ h => congrArg norm h)

lemma sub_density (I J : Laws M) :
    asDensity (I.sub J) = asDensity I - asDensity J := Integrable.toL1_sub _ _ I.ia J.ia

lemma scaled_density (z : ℂ) (I : Laws M) :
    asDensity (scaled z I) = z • asDensity I := by
  exact Integrable.toL1_smul _ I.ia z

lemma scaled_trace_exact (z : ℂ) (I : Laws M) :
    (scaled z I).trace = z*I.trace := integral_const_mul _ _

lemma mass_pairing (I J : Laws M) (x y : ℂ) :
    ‖x*I.trace-y*J.trace‖ ≤ ‖x • asDensity I - y • asDensity J‖ := by
  rw [← scaled_trace_exact,← scaled_trace_exact,← scaled_density,← scaled_density,
    ← sub_density,density_mass]
  exact Laws.diff_trace _ _

lemma apply_ratio {s : ℝ} (v : 0 ≤ s) (x y : ℂ) (I J : Laws (fine l M)) :
    ‖x • asDensity (I.out (Cut.whole l M) v) - y • asDensity (J.out (Cut.whole l M) v)‖ ≤
      ‖x • asDensity I - y • asDensity J‖ := by
  let c := Cut.whole l M
  let W := (scaled x I).sub (scaled y J)
  have e : ((scaled x (I.out c v)).sub (scaled y (J.out c v))).a = (W.out c v).a := by
    funext V
    simp only [W,scaled,Laws.out,Laws.sub,Cut.applyK,Complex.real_smul]
    simp_rw [mul_sub,mul_left_comm _ x,mul_left_comm _ y]
    rw [integral_sub,integral_const_mul,integral_const_mul]
    · exact (c.fiber v I.ia V).const_mul _
    · exact (c.fiber v J.ia V).const_mul _
  simp only [← scaled_density,← sub_density,density_mass]
  refine le_trans (le_of_eq ?_) (Laws.full v W)
  simp only [Laws.mass,c] at e ⊢
  rw [e]

lemma observed_contract (l : ℕ+) (τ : ℝ) (k : ℤ) (F : ℝ) (M : Shape) (n j : ℕ) :
    ‖observedDensity l τ k (n+1) F M - observedDensity l τ k (j+1) F M‖ ≤
      ‖observedDensity l τ k n (l.val*F) (fine l M) -
        observedDensity l τ k j (l.val*F) (fine l M)‖ := by
  let h : 0 ≤ max (F/τ) 0 := le_max_right _ _
  have e (I : Laws (fine l M)) : (I.out (Cut.whole l M) h).trace = I.trace :=
    Cut.exact h I.ia
  simp only [observedDensity,observed,e]
  exact apply_ratio h _ _ _ _

lemma observed_mass (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) {F : ℝ} (f : 0 < F) :
    0 < ‖(observed l τ k n F M).trace‖ := by
  induction n generalizing M F with
  | zero =>
    exact (norm_pos_iff.mpr (ne_of_apply_ne Complex.re
      (show (Z M F k).re ≠ (0:ℂ).re from (Torus.strict_trace M f.le k).2.ne')))
  | succ n ih =>
    rw [observed]
    have g (I : Laws (fine l M)) (s : ℝ) (h : 0 ≤ s) : (I.out (Cut.whole l M) h).trace = I.trace :=
      Cut.exact h I.ia
    rw [g]
    exact ih _ (mul_pos (by positivity) f)

/-- A bound at arbitrarily late common stops suffices for total variation
convergence at any fixed observation grid in the window. -/
def StopCauchy (l : ℕ+) (τ : ℝ) (k : ℤ) (a V ε F : ℝ) :=
  ∀ M : Shape, WindowSize a V F M → ∃ d : ℕ, ∀ n j : ℕ, d ≤ n → d ≤ j →
    ‖observedDensity l τ k n F M - observedDensity l τ k j F M‖ ≤ ε

lemma enlarge_window (v : WindowSize a V F M) (l : ℕ+) :
    WindowSize a V (l.val*F) (fine l M) := by
  constructor
  · intro i
    rw [mul_left_comm]
    change (l.val:ℝ)*(a*F) ≤ ((l.val*(M i).val:ℕ):ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (v.1 i) (Nat.cast_nonneg l.val)
  · rw [Forest.count_dilation,mul_pow,mul_left_comm V]
    exact mul_le_mul_of_nonneg_left v.2 (by positivity)

lemma StopCauchy.past {ε : ℝ} (p : StopCauchy l τ k a V ε (l.val*F)) :
    StopCauchy l τ k a V ε F := by
  intro M v
  obtain ⟨d,w⟩ := p _ (enlarge_window v l)
  refine ⟨d+1,?_⟩
  rintro (_|n) (_|j) hn hj
  · omega
  · omega
  · omega
  exact (observed_contract ..).trans (w _ _ (by omega) (by omega))

lemma StopCauchy.shift {ε : ℝ} (j : ℕ)
    (p : StopCauchy l τ k a V ε ((l.val:ℝ)^j*F)) :
    StopCauchy l τ k a V ε F := by
  induction j generalizing F with
  | zero => simpa using p
  | succ j ih =>
    rw [pow_succ,mul_assoc] at p
    exact (ih p).past

theorem observations_converge (hl : 1 < l.val)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, StopCauchy l τ k a V ε x)
    (f : 0 < F) (v : WindowSize a V F M) :
    ∃ Z : DensitySpace M, Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 Z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε u
  have g : Tendsto (fun j : ℕ => (l.val:ℝ)^j*F) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < l.val by exact_mod_cast hl)).atTop_mul_const f
  obtain ⟨j,w⟩ := (g.eventually (h _ (half_pos u))).exists
  obtain ⟨d,m⟩ := w.shift j M v
  refine ⟨d,fun n e j i => ?_⟩
  rw [dist_eq_norm]
  exact (m n j e i).trans_lt (half_lt_self u)

lemma normalized_density (I : Laws M) (f : Field M → ℂ) :
    I.normalizedProbe f = ∫ U, f U * (I.trace⁻¹ • asDensity I : DensitySpace M) U ∂prior M := by
  rw [Laws.normalizedProbe,Laws.probe,← integral_div]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul I.trace⁻¹ (asDensity I),I.ia.coeFn_toL1] with u g h
  rw [g,Pi.smul_apply,smul_eq_mul,asDensity,h,div_eq_mul_inv]
  ring

lemma probe_continuity {f : Field M → ℂ} (m : Measurable f) {C : ℝ}
    (b : ∀ U, ‖f U‖ ≤ C) (G H : DensitySpace M) :
    ‖(∫ U, f U * G U ∂prior M) - (∫ U, f U * H U ∂prior M)‖ ≤ C * ‖G-H‖ := by
  have i (X : DensitySpace M) : Integrable (fun u => f u * X u) (prior M) := by
    have h := L1.integrable_coeFn X
    refine (h.norm.const_mul C).mono' (m.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (b u) (norm_nonneg _)
  rw [← integral_sub (i G) (i H),L1.norm_eq_integral_norm,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (G-H)).norm.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub G H] with u h
  rw [h,Pi.sub_apply,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (b u) (norm_nonneg _)

theorem observed_probe {Z : DensitySpace M}
    (v : Tendsto (fun n => observedDensity l τ k n F M) atTop (𝓝 Z))
    {f : Field M → ℂ} (m : Measurable f) {C : ℝ} (b : ∀ U, ‖f U‖ ≤ C) :
    Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
      (𝓝 (∫ U, f U * Z U ∂prior M)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have x := (tendsto_iff_norm_sub_tendsto_zero.mp v).const_mul C
  rw [mul_zero] at x
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) x
  rw [normalized_density]
  exact probe_continuity m b _ _

#print axioms observed_identify
#print axioms density_mass
#print axioms sub_density
#print axioms scaled_density
#print axioms scaled_trace_exact
#print axioms mass_pairing
#print axioms apply_ratio
#print axioms observed_contract
#print axioms observed_mass
#print axioms enlarge_window
#print axioms StopCauchy.past
#print axioms StopCauchy.shift
#print axioms observations_converge
#print axioms normalized_density
#print axioms probe_continuity
#print axioms observed_probe

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
