import ObservedFamily

/-!
# Joint continuity of the observed density

The prediction can jump on the fallback set in the integration variable.
Continuity is needed only in the parameter and the output configuration.
-/

set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Cells Comparison Real

variable {M N : Shape} {l : ℕ+} {k : ℤ} {n j : ℕ} {F τ a V : ℝ}
open Slice

lemma normal_continuous : Continuous Slice.normal := by
  have h : Continuous (Function.uncurry Slice.factor) :=
    Real.continuous_exp.comp (continuous_fst.mul (defect_continuous.comp continuous_snd)).neg
  have w := continuous_parametric_integral_of_continuous (μ := haar) (f := Slice.factor) h isCompact_univ
  rw [Measure.restrict_univ] at w
  exact w

def outputBound (M : Shape) (τ F : ℝ) :=
  1 / Slice.normal (max (F/τ) 0) ^ Fintype.card (Site M × Axis)

lemma output_bound_cont (M : Shape) (τ : ℝ) : Continuous (outputBound M τ) := by
  have h : Continuous (fun F : ℝ => max (F/τ) 0) :=
    (continuous_id.div_const _).max continuous_const
  exact continuous_const.div ((normal_continuous.comp h).pow _)
    (fun _ => pow_ne_zero _ (normal_pos _).ne')

lemma kernel_joint (l : ℕ+) (M : Shape) (τ : ℝ) (U : Field (fine l M)) :
    Continuous (fun x : ℝ × Field M => (Cut.whole l M).K (max (x.1/τ) 0) U x.2) := by
  have h : Continuous (fun x : ℝ × Field M => max (x.1/τ) 0) :=
    (continuous_fst.div_const _).max continuous_const
  have w : Continuous (fun x : ℝ × Field M => x.2 * (predict l M U)⁻¹) :=
    continuous_snd.mul continuous_const
  simp only [Cut.K,Cut.whole,mul_one,kernel,std]
  refine Continuous.div (continuous_finsetProd _ (fun i _ => ?_))
    ((normal_continuous.comp h).pow _) (fun _ => pow_ne_zero _ (normal_pos _).ne')
  exact Real.continuous_exp.comp
    (h.mul (defect_continuous.comp ((continuous_apply i).comp w))).neg

set_option maxHeartbeats 600000 in
theorem observed_continuous (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) :
    Continuous (fun x : ℝ × Field M => (observed l τ k n x.1 M).a x.2) := by
  induction n generalizing M with
  | zero =>
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.mul (energy_continuous.comp continuous_snd)).neg)).mul
        ((determinant_continuous k).comp continuous_snd)
  | succ n ih =>
    let I := fun F : ℝ => observed l τ k n (l.val*F) (fine l M)
    let c := Cut.whole l M
    let f := fun (x : ℝ × Field M) (U : Field (fine l M)) =>
      c.K (max (x.1/τ) 0) U x.2 • (I x.1).a U
    have j : Continuous (fun x : ℝ × Field (fine l M) => (I x.1).a x.2) :=
      (ih _).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro x
    let K := Set.Icc (x.1-1) (x.1+1)
    have v : K ∈ 𝓝 x.1 := Icc_mem_nhds (by linarith) (by linarith)
    obtain ⟨C,t⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := K ×ˢ (Set.univ : Set (Field (fine l M)))) j.continuousOn
    obtain ⟨D,u⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := K)
      (output_bound_cont M τ).continuousOn
    apply continuousAt_of_dominated (F := f) (μ := prior (fine l M)) _ _
      (integrable_const (D*C))
    · filter_upwards with U
      exact (kernel_joint l M τ U).continuousAt.smul
        (j.comp (continuous_fst.prodMk (continuous_const (y := U)))).continuousAt
    · filter_upwards with y
      exact (c.fiber (le_max_right (y.1/τ) 0) (I y.1).ia y.2).aestronglyMeasurable
    · filter_upwards [(continuous_fst.continuousAt (x := x)).preimage_mem_nhds v] with y hy
      filter_upwards with U
      have b := (c.bound (le_max_right (y.1/τ) 0) U y.2).trans
        ((le_abs_self (outputBound M τ y.1)).trans (u _ hy))
      unfold f
      rw [norm_smul]
      exact mul_le_mul b (t (y.1,U) ⟨hy,Set.mem_univ _⟩) (norm_nonneg _)
        ((norm_nonneg _).trans b)

theorem observed_trace_cont (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) :
    Continuous (fun F => (observed l τ k n F M).trace) := by
  simpa only [Laws.trace,Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := prior M)
      (f := fun F => (observed l τ k n F M).a) (observed_continuous l τ k n M) isCompact_univ)

def observedValue (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) (F : ℝ) (U : Field M) :=
  (observed l τ k n F M).trace⁻¹ * (observed l τ k n F M).a U

def limitValue (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (F : ℝ) (V : Field M) :=
  (Cut.whole l M).applyK (max (F/τ) 0) (⇑(observedLimit l τ k (fine l M) (l.val*F))) V

lemma ObservedBands.representative (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M) :
    (⇑(observedLimit l τ k M F)) =ᵐ[prior M] limitValue l τ k M F := by
  rw [← g.consistent ha s]
  exact ((fromDensity (observedLimit l τ k (fine l M) (l.val*F))).out
    (Cut.whole l M) (le_max_right (F/τ) 0)).ia.coeFn_toL1

lemma observed_value_eq (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) (F : ℝ) (V : Field M) :
    observedValue l τ k (n+1) M F V = (Cut.whole l M).applyK (max (F/τ) 0)
      (⇑(observedDensity l τ k n (l.val*F) (fine l M))) V := by
  let I := observed l τ k n (l.val*F) (fine l M)
  let c := Cut.whole l M
  have h : 0 ≤ max (F/τ) 0 := le_max_right _ _
  have e : (I.out c h).trace = I.trace := Cut.exact h I.ia
  change (I.out c h).trace⁻¹ * c.applyK _ I.a V = c.applyK _ (⇑(I.trace⁻¹ • asDensity I)) V
  rw [e,Cut.applyK,← integral_const_mul,Cut.applyK]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul I.trace⁻¹ (asDensity I),I.ia.coeFn_toL1] with U v w
  rw [v,Pi.smul_apply,smul_eq_mul,asDensity,w,Complex.real_smul,Complex.real_smul,mul_left_comm]

lemma output_difference (l : ℕ+) (τ : ℝ) (M : Shape) (F : ℝ) (U : Field M)
    (G H : DensitySpace (fine l M)) :
    ‖(Cut.whole l M).applyK (max (F/τ) 0) (⇑G) U -
      (Cut.whole l M).applyK (max (F/τ) 0) (⇑H) U‖ ≤ outputBound M τ F * ‖G-H‖ := by
  let c := Cut.whole l M
  have t : 0 ≤ max (F/τ) 0 := le_max_right _ _
  rw [Cut.applyK,Cut.applyK,← integral_sub (c.fiber t (L1.integrable_coeFn G) U)
    (c.fiber t (L1.integrable_coeFn H) U),L1.norm_eq_integral_norm,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (G-H)).norm.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub G H] with W h
  rw [h,Pi.sub_apply,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right (c.bound t W U) (norm_nonneg _)

lemma output_estimate (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (M : Shape) (F : ℝ) (U : Field M) :
    ‖limitValue l τ k M F U - observedValue l τ k (n+1) M F U‖ ≤
      outputBound M τ F * ‖observedLimit l τ k (fine l M) (l.val*F) -
        observedDensity l τ k n (l.val*F) (fine l M)‖ := by
  rw [observed_value_eq,limitValue]
  exact output_difference l τ M F U (observedLimit l τ k (fine l M) (l.val*F))
    (observedDensity l τ k n (l.val*F) (fine l M))

def ObservationDomain (a V : ℝ) (M : Shape) : Set (ℝ × Field M) :=
  {x | x.1 ∈ ObservationWindow a V M}

theorem ObservedBands.uniform_output (g : ObservedBands l τ k V) (ha : 0 < a)
    (hv : 0 < V) (M : Shape) :
    TendstoUniformlyOn (fun n x => observedValue l τ k (n+1) M x.1 x.2)
      (fun x => limitValue l τ k M x.1 x.2) atTop (ObservationDomain a V M) := by
  let K := Set.Icc (min 1 ((V*fraction a)⁻¹)) (((M 0).val:ℝ)/a)
  obtain ⟨C,u⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := K)
    (output_bound_cont M τ).continuousOn
  have cp : 0 < |C|+1 := by positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (g.uniform ha hv (fine l M))
    _ (div_pos he cp)] with n w x s
  change x.1 ∈ ObservationWindow a V M at s
  have p := w (l.val*x.1) ⟨mul_pos (by positivity) s.1,enlarge_window s.2 l⟩
  rw [dist_eq_norm] at p ⊢
  have e : outputBound M τ x.1 ≤ |C|+1 :=
    (le_abs_self _).trans ((u x.1 (ObservationWindow.bounds ha hv s)).trans
      ((le_abs_self C).trans (by linarith)))
  exact (output_estimate l τ k n M x.1 x.2).trans_lt
    ((mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_lt ((lt_div_iff₀' cp).mp p))

theorem ObservedBands.continuous_output (g : ObservedBands l τ k V) (ha : 0 < a)
    (hv : 0 < V) (M : Shape) :
    ContinuousOn (fun x => limitValue l τ k M x.1 x.2) (ObservationDomain a V M) := by
  apply (g.uniform_output ha hv M).continuousOn
  apply Eventually.frequently
  filter_upwards with n
  have j : Continuous (fun x : ℝ × Field M => (observed l τ k (n+1) x.1 M).trace) :=
    (observed_trace_cont l τ k (n+1) M).comp continuous_fst
  exact (j.continuousOn.inv₀ (fun x hx =>
    norm_pos_iff.mp (observed_mass l τ k (n+1) M
      (show x.1 ∈ ObservationWindow a V M from hx).1))).mul
    (observed_continuous l τ k (n+1) M).continuousOn

#print axioms normal_continuous
#print axioms output_bound_cont
#print axioms kernel_joint
#print axioms observed_continuous
#print axioms observed_trace_cont
#print axioms ObservedBands.representative
#print axioms observed_value_eq
#print axioms output_difference
#print axioms output_estimate
#print axioms ObservedBands.uniform_output
#print axioms ObservedBands.continuous_output

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
