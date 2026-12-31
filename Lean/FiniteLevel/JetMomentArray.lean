import JetGaussian
import LoopMarkedSampleExp
/-!
# Integrable occurrence-valued fields for the first interaction correction

Form the unnormalized insertions in the absolutely summable algebra.
Continuous coefficient maps then commute with high integration.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)

def letter (i : Option (Fin n)) (X : ι → Colour.Triple) (a : α) : Taylor α :=
  if tag a = i then (label V).term P X a else 0

def field (i : Option (Fin n)) (X : ι → Colour.Triple) : Taylor α :=
  ∑' a, letter V P tag i X a

variable (row : Row V P)

include row in
lemma letter_price (i : Option (Fin n)) (X : ι → Colour.Triple) :
    ∀ a, ‖letter V P tag i X a‖ ≤ ((label V).family P (fixed _ _ (retain V P row))).sup a := by
  let D := (label V).family P (fixed _ _ (retain V P row))
  have nn (a : α) : 0 ≤ D.sup a := mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)
  intro a
  unfold letter
  split
  · refine (D.bound a X).trans ?_
    apply mul_le_mul_of_nonneg_left _ (D.Cnn a)
    simpa using prod_le_prod (s:=univ) (f:=fun j => D.Q (X (D.slot a j)))
      (g:=fun _ => D.B) (fun j _ => D.Qnn _) (fun j _ => D.top _)
  rw [norm_zero]
  exact nn a

include row in
lemma collected (i : Option (Fin n)) (X : ι → Colour.Triple) :
    HasSum (letter V P tag i X) (field V P tag i X) := by
  apply Summable.hasSum
  let D := (label V).family P (fixed _ _ (retain V P row))
  refine Summable.of_norm_bounded D.abs ?_
  exact letter_price V P tag row i X


include row in
lemma read (hv : ∀ a, ‖v a‖ ≤ 1) (i : Option (Fin n)) (X : ι → Colour.Triple) :
    test (character v hv) (field V P tag i X) = TagMoment.field V P tag v i X := by
  rw [← ((Evaluation.test (character v hv)).hasSum (collected V P tag row i X)).tsum_eq]
  apply tsum_congr
  intro a
  by_cases e : tag a = i <;> simp [letter,item,e,Occurrence.term]

structure Limited {Ω : Type} [MeasurableSpace Ω] (f : Ω → Taylor α) : Prop where
  meas : StronglyMeasurable f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖f X‖ ≤ C

include row in
theorem limited (i : Option (Fin n)) : Limited (field V P tag i) := by
  let D := (label V).family P (fixed _ _ (retain V P row))
  have nn (a : α) : 0 ≤ D.sup a := mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)
  constructor
  · apply StronglyMeasurable.tsum (f:=fun a X => letter V P tag i X a)
    intro a
    by_cases e : tag a = i
    · simp only [letter,if_pos e]
      exact (D.meas a).stronglyMeasurable
    simp only [letter,if_neg e]
    exact stronglyMeasurable_const
  refine ⟨∑' a, D.sup a,tsum_nonneg nn,fun X => ?_⟩
  apply (collected V P tag row i X).norm_le_of_bounded D.abs.hasSum
  exact letter_price V P tag row i X

omit [Countable α]
open NormedSpace
lemma exponential_norm (F : Taylor α) : ‖exp F‖ ≤ Real.exp ‖F‖ := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂:=ℝ) F)).trans
    ((norm_expSeries_summable' (𝕂:=ℝ) F).tsum_le_tsum ?_ (expSeries_summable' (𝕂:=ℝ) ‖F‖))
  intro j
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le F j) (by positivity)

variable {Ω : Type} [MeasurableSpace Ω] {f g : Ω → Taylor α}

lemma Limited.exp (b : Limited f) : Limited (fun X => NormedSpace.exp (f X)) := by
  obtain ⟨C,_,h⟩ := b.bound
  exact ⟨NormedSpace.exp_continuous.comp_stronglyMeasurable b.meas,
    Real.exp C,(Real.exp_pos _).le,fun X => (exponential_norm _).trans (Real.exp_le_exp.mpr (h X))⟩

lemma Limited.mul (a : Limited f) (b : Limited g) : Limited (fun X => f X * g X) := by
  obtain ⟨C,c,h⟩ := a.bound
  obtain ⟨D,d,u⟩ := b.bound
  exact ⟨a.meas.mul b.meas,C*D,mul_nonneg c d,fun X =>
    (norm_mul_le _ _).trans (mul_le_mul (h X) (u X) (norm_nonneg _) c)⟩

lemma Limited.integrable (b : Limited f) (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C,_,h⟩ := b.bound
  exact (integrable_const C).mono' b.meas.aestronglyMeasurable (Eventually.of_forall h)

#print axioms read
#print axioms limited
end YMCS.Curvature.Jet.Response
end
