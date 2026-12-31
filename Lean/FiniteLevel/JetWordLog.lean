import JetWordRead
/-!
# The exact signed logarithm in the enlarged alphabet

The denominator is the same integral with the root deleted. No
absolute value of the density is substituted for that denominator.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Ring
namespace YMCS.Curvature.WordBound
open Monomials OrderedExp CountWords AbsoluteSeries Evaluation OwnerLimit

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι] [Countable α]
  (D : Data ι α E ℂ) {b : ℝ} (d : ℕ) (hb : 1 ≤ b) {u : α → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1)

theorem recover (B : Finset ι) (X : ι → E) :
    test (readout d D.degree hb hu) (∏ i ∈ B, column D d hb B i X) =
      Complex.exp (∑' a, if D.S a ⊆ B then u a * D.term a X else 0) := by
  let v := readout d D.degree hb hu
  have m : test v (∏ i ∈ B, column D d hb B i X) = ∏ i ∈ B, test v (column D d hb B i X) :=
    map_prod (evaluate v) _ _
  rw [m,Complex.exp_eq_exp_ℂ]
  simp_rw [v,read_column]
  rw [← NormedSpace.exp_sum,← Summable.tsum_finsetSum
    (fun i (_ : i ∈ B) => (available D hu B i X).of_norm)]
  congr 1
  refine tsum_congr fun a => ?_
  rw [← mul_sum]
  change u a * (∑ i ∈ B, if i ∈ B ∧ D.S a ⊆ B then D.f i X a else 0) = _
  split
  · next h =>
    rw [sum_congr rfl (fun i hi => if_pos (And.intro hi h))]
    rw [show ∑ i ∈ B, D.f i X a = D.term a X from
      Assignment.reconstruct (D.some a) ((D.sub a).trans h) D.Q (D.term a) X]
  · next h => simp [h]

variable [DecidableEq α] (μ : Measure (ι → E)) [IsProbabilityMeasure μ]

def scalar (B : Finset ι) (u : α → ℂ) :=
   ∫ X, Complex.exp (∑' a, if D.S a ⊆ B then u a * D.term a X else 0) ∂μ

set_option maxHeartbeats 800000 in
theorem signed_log (ind : Owner.Lists.Independent μ) (e : E)
    (ok : ∀ L, (book D d hb).Small μ L 1) {B : Finset ι} {x : ι} (hx : x ∈ B) :
    ∃ c : Index α → ℂ, Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ 1 ∧
      ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) →
      HasSum (fun i => Occurrence.power (signals D.degree b d u) i * c i)
        (Complex.log (scalar D μ B u / scalar D μ (B.erase x) u)) := by
  let Q := book D d hb
  let f := ListLimit.full Q.S (Q.amplitude μ)
  have h : ListLimit.Admits Q.S (Q.w μ) (Q.amplitude μ) (1^2) :=
    fun L => Q.data μ ind e (ok L)
  have unit (F) : IsUnit (f F) := (ListLimit.stable h F).1
  have read (F) (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 1) :
      test (readout d D.degree hb hv) (f F) = scalar D μ F v := by
    have ef : f F = ∫ X, ∏ i ∈ F, column D d hb F i X ∂μ :=
      identify Q μ ind e ok (expansion D d hb F)
    have it : Integrable (fun X => ∏ i ∈ F, column D d hb F i X) μ := by
      by_contra bad
      have t := ((unit F).map (evaluate (readout d D.degree hb hv))).ne_zero
      exact t (by rw [ef,integral_undef bad,map_zero])
    rw [ef, ← (test _).integral_comp_comm it]
    exact integral_congr_ae (Filter.Eventually.of_forall (recover D d hb hv F))
  let z := f B * (f (B.erase x))⁻¹ʳ - 1
  have sl : ‖z‖ < 1 := ((ListLimit.stable h B).2 x hx).trans_lt (by norm_num)
  obtain ⟨_,cv,sz⟩ := ListLimit.full_log h hx
  have a := absolute (ArrayLog.series z)
  refine ⟨fun i => entry i (ArrayLog.series z),a.1,
    a.2.trans ((ArrayLog.absolute cv sz).trans (by norm_num)),?_⟩
  intro v hv
  rw [← read B v hv,← read (B.erase x) v hv,
    ← LogSeries.recover _ _ _ (unit _) cv sl]
  exact (Evaluation.converges _ _).hasSum

#print axioms signed_log
end YMCS.Curvature.WordBound
end
