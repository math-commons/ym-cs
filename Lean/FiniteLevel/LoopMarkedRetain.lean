import LoopMarkedDeletionJet
import LoopMarkedMoment

/-!
# Equality of all lower sectors on the physical box preserves the leading source difference
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}
open YMCS.Curvature.Jet
variable {ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (p q : α → ℂ) (hp : ∀ a, ‖p a‖ ≤ 1) (hq : ∀ a, ‖q a‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (B : Finset ι) (live : IsUnit (high (label V) P μ B))

def SameBelow (B : Finset ι) (n : ℕ) : Prop :=
  ∀ᵐ X ∂YMCS.Conditioned.product μ (P.δ/P.t), ∀ j < n,
    band V P p B j X = band V P q B j X

include hp hq row live in
omit [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma integrated (h : SameBelow V P p q μ B n) (j : ℕ) (hj : j ≤ n) :
    change (highOrder V) (character p hp) (character q hq) j (high (label V) P μ B) =
      ∫ X, band V P p B j X - band V P q B j X ∂YMCS.Conditioned.product μ (P.δ/P.t) := by
  let f (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (X : ι → E) :=
    sample (highOrder V) (character u hu) j (NormedSpace.exp (raw V P B X))
  have g (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) :=
    sample_moment V P u hu μ B live j (f u hu) (fun _ => rfl)
  rw [changed,(g p hp).2,(g q hq).2,← integral_sub (g p hp).1 (g q hq).1]
  apply integral_congr_ae
  filter_upwards [h] with X hx
  have c : Coincide (highOrder V) (character p hp) (character q hq) n (raw V P B X) := by
    intro i hi
    rw [sample_band V P p hp row,sample_band V P q hq row,hx i hi]
  have z (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) :
      sample (highOrder V) (character u hu) 0 (raw V P B X) = 0 := by
    rw [sample_band V P u hu row,band_zero]
  unfold f
  rw [← changed,exp_change (order_add V) (order_zero V) c (z p hp) (z q hq) hj,
    changed,sample_band V P p hp row,sample_band V P q hq row]

include hp hq row live in
omit [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma retain_below (h : SameBelow V P p q μ B n) :
    Coincide (highOrder V) (character p hp) (character q hq) n (high (label V) P μ B) := by
  intro i hi
  refine sub_eq_zero.mp ?_
  rw [← changed,integrated V P p q hp hq μ row B live h i hi.le]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [h] with X hx
  rw [hx i hi,sub_self]

#print axioms integrated
#print axioms retain_below
end YMCS.Torus.WilsonLoop.Marked.High

