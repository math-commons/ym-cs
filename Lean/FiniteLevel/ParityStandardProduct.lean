import ParityStandardBall
/-!
# Product conditioning and the Gaussian on the Hilbert sum of high modes
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι] {r : ℝ}

def full (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (ι → E) :=
  Measure.pi fun _ => stdGaussian E

instance full_prob : IsProbabilityMeasure (full ι E) := by unfold full; infer_instance

def window (ι E : Type) [NormedAddCommGroup E] (r : ℝ) :=
  Set.univ.pi fun _ : ι => closedBall (0:E) r

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measurable_window : MeasurableSet (window ι E r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_closedBall

theorem full_mass :
    full ι E (window ι E r) = stdGaussian E (closedBall 0 r) ^ Fintype.card ι := by
  rw [full,window,Measure.pi_pi,prod_const,card_univ]

theorem full_restrict (hr : 0 < r) :
    (full ι E).restrict (window ι E r) =
      full ι E (window ι E r) • product volume r := by
  haveI := prob (volume : Measure E) hr
  rw [full_mass,full,window,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,product,Measure.pi_pi]
  simp only [std_restrict hr,Measure.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

theorem full_standard :
    (full ι E).map (WithLp.toLp 2) = stdGaussian (PiLp 2 fun _ : ι => E) := by
  apply Measure.ext_of_charFun
  funext t
  rw [full,charFun_pi (E:=fun _ : ι => E),charFun_stdGaussian,← Complex.ofReal_pow,PiLp.norm_sq_eq_of_L2]
  simp only [charFun_stdGaussian,← Complex.exp_sum,← Complex.ofReal_pow,
    ← Finset.sum_div,Finset.sum_neg_distrib,Complex.ofReal_sum]

theorem full_eval (f : PiLp 2 (fun _ : ι => E) → ℝ) :
    (∫ x, f (WithLp.toLp 2 x) ∂full ι E) = ∫ y, f y ∂stdGaussian (PiLp 2 fun _ : ι => E) := by
  rw [← full_standard,← MeasurableEquiv.coe_toLp,integral_map_equiv]

#print axioms full_mass
#print axioms full_restrict
#print axioms full_standard
#print axioms full_eval
end YMCS.Conditioned
end
