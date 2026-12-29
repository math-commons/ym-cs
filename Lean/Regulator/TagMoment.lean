import TagStep

/-!
# The physical moment comparison at one integration

Separate the scalar coefficients of the original exponent and its tags.
Every result below stays at the physical inverse coupling. The auxiliary
tag indices are accounted for by the same row bound as high positions.
-/

namespace YMCS.TagMoment
open Finset MeasureTheory Vertices CountableRows RootError
open TagStep TiltProduct MarkedIntegral
noncomputable section
variable {ι α τ E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq τ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Countable α]
    (V : Input ι α E ℂ) (P : Parameters)
    (j : τ ↪ ι) (tag : α → Option τ) (v : α → ℂ)

def item (t : Option τ) (X : ι → E) (a : α) :=
  if tag a = t then v a * V.term P X a else 0

def field (t : Option τ) (X : ι → E) := ∑' a, item V P tag v t X a

def marked (z : τ → ℂ) (a : α) :=
  match tag a with
  | none => v a
  | some i => z i * v a

def Support : Prop := ∀ a i, j i ∈ V.S a ↔ tag a = some i

variable (row : Row V P) (hv : ∀ a, ‖v a‖ ≤ 1)
include row hv

omit [Countable α] [BorelSpace E] in
theorem sums (t : Option τ) (X : ι → E) :
    HasSum (item V P tag v t X) (field V P tag v t X) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (terms V P (fixed V P row) X).norm (fun a => ?_)
  unfold item
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv a)
  · rw [norm_zero]; exact norm_nonneg _

theorem finite (t : Option τ) : Bounded (field V P tag v t) := by
  let D := V.family P (fixed V P row)
  constructor
  · refine Measurable.tsum (f := fun a X => item V P tag v t X a) ?_
    intro a
    by_cases h : tag a = t
    · simp only [item,if_pos h]
      exact measurable_const.mul (D.meas a)
    simp only [item,if_neg h]
    exact measurable_const
  have nn (a : α) : 0 ≤ D.sup a := mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)
  refine ⟨∑' a, D.sup a,tsum_nonneg nn,fun X => ?_⟩
  apply (sums V P tag v row hv t X).norm_le_of_bounded D.abs.hasSum
  intro a
  unfold item
  split
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hv a)).trans ((D.bound a X).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (D.Cnn a)
    simpa using prod_le_prod (s := univ)
      (f := fun k => D.Q (X (D.slot a k))) (g := fun _ => D.B)
      (fun k _ => D.Qnn _) (fun k _ => D.top _)
  · rw [norm_zero]
    exact nn a

omit row hv [Countable α] [BorelSpace E] in
theorem criterion (hit : Support V j tag) (a : α) (s : Finset τ) :
    V.S a ⊆ active j s ↔ ∀ i, tag a = some i → i ∈ s := by
  constructor
  · intro h i e
    exact (at_tag j s i).mp (h ((hit a i).mpr e))
  · intro h x hx
    rw [TagStep.mem]
    intro i eq
    subst x
    exact h i ((hit a i).mp hx)

omit [Countable α] [BorelSpace E] in
theorem recovery (hit : Support V j tag) (z : τ → ℂ) (s : Finset τ) (X : ι → E) :
    PatchLaw.exponent V P (active j s) (marked tag v z) X =
      field V P tag v none X + ∑ i ∈ s, z i * field V P tag v (some i) X := by
  let f (i : τ) (a : α) := z i * item V P tag v (some i) X a
  let c (i : τ) := z i * field V P tag v (some i) X
  have h : ∀ i ∈ s, HasSum (f i) (c i) :=
    fun i _ => (sums V P tag v row hv (some i) X).mul_left (z i)
  have g := (sums V P tag v row hv none X).add (hasSum_sum h)
  unfold PatchLaw.exponent
  refine HasSum.tsum_eq (g.congr_fun ?_)
  intro a
  simp only [criterion V j tag hit,f,marked,item]
  cases e : tag a with
  | none => simp
  | some i =>
    simp [mul_ite,← mul_assoc]

def density (X : ι → E) := Complex.exp (field V P tag v none X)
def F (i : τ) := field V P tag v (some i)
variable (μ : Measure E)

omit [Countable α] [BorelSpace E] in
theorem generate (hit : Support V j tag) (z : τ → ℂ) :
    Z j V P μ (marked tag v z) =
      gen (Conditioned.product μ (P.δ/P.t)) (density V P tag v) (F V P tag v) z := by
  funext s
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  change Complex.exp (PatchLaw.exponent V P (active j s) (marked tag v z) X) = _
  rw [recovery V P j tag v row hv hit,Complex.exp_add,Complex.exp_sum]
  rfl

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    {Y : Type*} [DecidableEq Y] [PseudoMetricSpace Y]
    {p : ι → Y} {D : α → ℝ} {σ R K : ℝ}

omit hv in
theorem moments (dim : Module.finrank ℝ E = 3) (slack : P.t < P.u)
    (hit : Support V j tag) (L : Spacing V.S j p D R) (hs : 0 ≤ σ) (hr : 0 ≤ R)
    (bound : ∀ a, ‖v a‖ * Real.exp (σ*D a) ≤ 1)
    (s : Finset τ) (c : τ → ℂ) (size : ∀ i, ‖c i‖ ≤ K) :
    let ν := Conditioned.product (ι := ι) μ (P.δ/P.t)
    let W := law ν (density V P tag v)
    let A := fun i X => F V P tag v i X + c i
    let a := (P.t/P.u)^2
    ‖(∫ X, W X * ∏ i ∈ s, A i X ∂ν) -
      ∏ i ∈ s, ∫ X, W X * A i X ∂ν‖ ≤
        Real.exp K ^ s.card * (2*s.card*(Real.exp (-(σ*R))*a)*Real.exp a ^ s.card) := by
  letI := Conditioned.prob μ (div_pos (P.tp.trans_le P.td) P.tp)
  have disk := (RootError.disk (from_unit V v bound ∅) hs L.nn).1
  let ν := Conditioned.product (ι := ι) μ (P.δ/P.t)
  letI : IsProbabilityMeasure ν := by unfold ν Conditioned.product; infer_instance
  have u : Integrable (density V P tag v) ν := by
    have n := finite V P tag v row disk none
    obtain ⟨C,_,g⟩ := n.bound
    apply Integrable.of_bound n.meas.cexp.aestronglyMeasurable (Real.exp C)
    exact Filter.Eventually.of_forall fun X => (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.mpr (g X))
  apply TiltProduct.moments ν _ (F V P tag v) s u (fun i => finite V P tag v row disk _)
    c size
  intro z hz
  rw [← generate V P j tag v row disk μ hit z]
  apply test j V P μ dim row slack _ L hs hr
  intro a
  have eq : ‖marked tag v z a‖ = ‖v a‖ := by
    unfold marked
    split
    · rfl
    · rw [norm_mul,hz,one_mul]
  rw [eq]
  exact bound a

end
end YMCS.TagMoment
