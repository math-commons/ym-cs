import LoopMarkedBand

/-!
# Clipped homogeneous moments of the actual exponential mass
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (v : α → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)


def second (B : Finset ι) (X : ι → E) :=
  band V P v B 2 X + (band V P v B 1 X)^2/2

def moment (B : Finset ι) :=
  ∫ X, second V P v B X ∂YMCS.Conditioned.product μ (P.δ/P.t)

variable (A : Finset ι) (live : IsUnit (high (label V) P μ A))

include live

omit [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem sample_moment (n : ℕ) (f : (ι → E) → ℂ)
    (eq : ∀ X, sample (highOrder V) (character v hv) n (NormedSpace.exp (raw V P A X)) = f X) :
    Integrable f (YMCS.Conditioned.product μ (P.δ/P.t)) ∧
    sample (highOrder V) (character v hv) n (high (label V) P μ A) =
      ∫ X, f X ∂YMCS.Conditioned.product μ (P.δ/P.t) := by
  let ν := YMCS.Conditioned.product (ι:=ι) μ (P.δ/P.t)
  have e : high (label V) P μ A = ∫ X, NormedSpace.exp (raw V P A X) ∂ν := by
    unfold high ν
    apply integral_congr_ae
    filter_upwards with X
    congr 1
    apply tsum_congr
    intro a
    simp only [part,label]
  rw [e] at live ⊢
  have hi : Integrable (fun X => NormedSpace.exp (raw V P A X)) ν := by
    by_contra bad
    have g := (live.map (YMCS.Evaluation.evaluate (character v hv))).ne_zero
    rw [integral_undef bad,map_zero] at g
    exact g rfl
  let h := sample (highOrder V) (character v hv) n
  refine ⟨(h.integrable_comp hi).congr (Eventually.of_forall eq),?_⟩
  rw [← h.integral_comp_comm hi]
  exact integral_congr_ae (Eventually.of_forall eq)

include row
omit [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem second_moment :
    Integrable (second V P v A) (YMCS.Conditioned.product μ (P.δ/P.t)) ∧
    sample (highOrder V) (character v hv) 2 (high (label V) P μ A) = moment V P v μ A := by
  apply sample_moment V P v hv μ A live
  intro X
  rw [exp_two _ _ (order_add V) (order_zero V) _ (by
    rw [sample_band V P v hv row,band_zero])]
  rw [sample_band V P v hv row,sample_band V P v hv row]
  rfl

omit [Countable α] in
theorem mass_begin :
    sample (highOrder V) (character v hv) 0 (high (label V) P μ A) = 1 ∧
    sample (highOrder V) (character v hv) 1 (high (label V) P μ A) = 0 := by
  letI := YMCS.Conditioned.prob μ (cap_pos P)
  let ν := YMCS.Conditioned.product (ι:=ι) μ (P.δ/P.t)
  letI : IsProbabilityMeasure ν := by unfold ν YMCS.Conditioned.product; infer_instance
  have z (X : ι → E) : sample (highOrder V) (character v hv) 0 (raw V P A X) = 0 := by
    rw [sample_band V P v hv row,band_zero]
  have p := sample_moment V P v hv μ A live 0 (fun _ => 1)
    (fun X => exp_zero _ _ (order_add V) (order_zero V) _ (z X))
  have q := sample_moment V P v hv μ A live 1 (band V P v A 1)
    (fun X => (exp_one _ _ (order_add V) (order_zero V) _ (z X)).trans
      (sample_band V P v hv row A 1 X))
  rw [p.2,q.2]
  refine ⟨?_,?_⟩
  · change (∫ _X : ι → E, (1:ℂ) ∂ν) = 1
    rw [integral_const,probReal_univ,one_smul]
  have f := YMCS.Conditioned.flip (ι:=ι) μ (cap_pos P)
  have h := f.integral_comp measurableEmbedding_neg (band V P v A 1)
  simp only [band_odd,integral_neg] at h
  linear_combination -h/2

#print axioms sample_moment
#print axioms second_moment
#print axioms mass_begin
end YMCS.Torus.WilsonLoop.Marked.High
