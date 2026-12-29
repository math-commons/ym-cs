import Activities
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# From independent high variables to a local logarithm

The independent coordinates can have any laws. A list depends on several
coordinates. Only its nonnegative bound needs to depend on the owner alone.
There is no positivity assumption on the list functions.

The bounded envelope is for a finite truncation on the physical balls.
No bound on its supremum uniform in the cutoff is used.
-/

open ProbabilityTheory MeasureTheory Finset YMCS.Activities
open scoped Ring

namespace YMCS.Owner

variable {ι κ E R : Type*} [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace E] [NormedCommRing R] [NormOneClass R]
  [NormedAlgebra ℝ R] [CompleteSpace R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

noncomputable section

/-- For a label set L the list φ k is tested at an array X of independent
triples. S k contains the comparison sites used in assigning its owner. -/
structure Lists (ι κ E R : Type*) [MeasurableSpace E] [NormedCommRing R] [MeasurableSpace R]
    where
  S : κ → Finset ι
  o : κ → ι
  owns : ∀ k, o k ∈ S k
  φ : κ → (ι → E) → R
  depends : ∀ k X Y, (∀ i ∈ S k, X i = Y i) → φ k X = φ k Y
  meas : ∀ k, Measurable (φ k)
  b : κ → E → ℝ
  measurable_b : ∀ k, Measurable (b k)
  nn : ∀ k z, 0 ≤ b k z
  bounded : ∀ k, ∃ M, ∀ z, b k z ≤ M
  gain : κ → ℝ
  positive : ∀ k, 0 ≤ gain k
  dominated : ∀ k X, ‖φ k X‖ ≤ gain k * b k (X (o k))

namespace Lists

variable (D : Lists ι κ E R) (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
  {P K J L : Finset κ} {s : ℝ}

def W (k : κ) (X : ι → E) : ℝ := D.b k (X (D.o k))
def w (k : κ) : ℝ := ∫ X, D.W k X ∂μ
def prodList (P : Finset κ) (X : ι → E) : R := ∏ k ∈ P, D.φ k X
def env (P : Finset κ) (X : ι → E) : ℝ := ∏ k ∈ P, D.W k X

open scoped Classical in
def amplitude (P : Finset κ) : R :=
  if Set.InjOn D.o (P : Set κ) then ∫ X, D.prodList P X ∂μ else 0

def Independent : Prop := iIndepFun (fun i (X : ι → E) => X i) μ

omit [NormOneClass R] [CompleteSpace R] [NormedAlgebra ℝ R] [BorelSpace R]
  [SecondCountableTopology R] [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma owner_meas (k : κ) : Measurable (D.W k) :=
  (D.measurable_b k).comp (measurable_pi_apply (D.o k))

omit [NormOneClass R] [CompleteSpace R] [NormedAlgebra ℝ R] [BorelSpace R]
  [SecondCountableTopology R] [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma w_nonneg (k : κ) : 0 ≤ D.w μ k :=
  integral_nonneg (fun X => D.nn k (X (D.o k)))

omit [NormOneClass R] [CompleteSpace R] [NormedAlgebra ℝ R] [BorelSpace R]
  [SecondCountableTopology R] [DecidableEq κ] [DecidableEq ι] in
lemma env_integrable (P : Finset κ) : Integrable (D.env P) μ := by
  choose M hM using D.bounded
  have meas : Measurable (D.env P) := P.measurable_prod (fun k _ => D.owner_meas k)
  refine Integrable.of_bound meas.aestronglyMeasurable (∏ k ∈ P, M k) ?_
  exact Filter.Eventually.of_forall (fun X => by
    have h0 : ∀ k ∈ P, 0 ≤ D.W k X := fun k _ => D.nn k _
    rw [env, Real.norm_of_nonneg (prod_nonneg h0)]
    exact prod_le_prod h0 (fun k _ => hM k _))

omit [CompleteSpace R] [NormedAlgebra ℝ R] [DecidableEq κ] [DecidableEq ι] [BorelSpace R] [SecondCountableTopology R] in
lemma pointwise (P : Finset κ) (X : ι → E) :
    ‖D.prodList P X‖ ≤ (∏ k ∈ P, D.gain k) * D.env P X := by
  unfold prodList env
  rw [← prod_mul_distrib]
  exact (Finset.norm_prod_le _ _).trans
    (prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => D.dominated k X))

omit [CompleteSpace R] [NormedAlgebra ℝ R] [DecidableEq κ] [DecidableEq ι] in
lemma list_integrable (P : Finset κ) : Integrable (D.prodList P) μ := by
  have meas : Measurable (D.prodList P) := P.measurable_prod (fun k _ => D.meas k)
  refine ((D.env_integrable μ P).const_mul (∏ k ∈ P, D.gain k)).mono'
    meas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  exact fun X => D.pointwise P X

omit [NormOneClass R] [CompleteSpace R] [NormedAlgebra ℝ R] [BorelSpace R]
  [SecondCountableTopology R] [DecidableEq κ] [DecidableEq ι] [IsProbabilityMeasure μ] in
lemma envelope_product (ind : Independent μ) (fresh : Set.InjOn D.o (J : Set κ)) :
    (∫ X, D.env J X ∂μ) = ∏ k ∈ J, D.w μ k := by
  let own : J → ι := fun k => D.o k
  have inj : Function.Injective own := Set.injOn_iff_injective.mp fresh
  have h : iIndepFun (fun k : J => D.W k) μ := by
    have h' := iIndepFun.precomp inj ind
    exact h'.comp (fun k : J => D.b k) (fun k => D.measurable_b k)
  have eq := h.integral_fun_prod_eq_prod_integral
    (fun k => (D.owner_meas k).aestronglyMeasurable)
  have inner (X : ι → E) : (∏ k : J, D.W k X) = D.env J X :=
    prod_coe_sort J (fun k => D.W k X)
  simp_rw [inner] at eq
  exact eq.trans (prod_coe_sort J (D.w μ))

omit [CompleteSpace R] [NormedAlgebra ℝ R] [NormOneClass R] [DecidableEq κ] in
private lemma restrict_list (e0 : E) (P : Finset κ) :
    ∃ f : (↥(sites D.S P) → E) → R, Measurable f ∧
      (fun X : ι → E => f (fun i => X i)) = D.prodList P := by
  let T := sites D.S P
  let fill : (↥T → E) → (ι → E) :=
    fun U i => if h : i ∈ T then U ⟨i,h⟩ else e0
  have hm : Measurable fill := by
    refine measurable_pi_lambda _ ?_
    intro i
    by_cases h : i ∈ T
    · simp only [fill, dif_pos h]
      exact measurable_pi_apply _
    · simp only [fill, dif_neg h]
      exact measurable_const
  have meas : Measurable (D.prodList P) := P.measurable_prod (fun k _ => D.meas k)
  refine ⟨D.prodList P ∘ fill, meas.comp hm, ?_⟩
  funext X
  apply prod_congr rfl
  intro k hk
  apply D.depends
  intro i hi
  have h : i ∈ T := term_sub D.S hk hi
  simp only [fill, dif_pos h]

omit [DecidableEq κ] in
lemma disjoint_integral (ind : Independent μ) (e0 : E)
    (hd : Disjoint (sites D.S P) (sites D.S K)) :
    (∫ X, D.prodList P X * D.prodList K X ∂μ) =
    (∫ X, D.prodList P X ∂μ) * (∫ X, D.prodList K X ∂μ) := by
  have h : IndepFun (D.prodList P) (D.prodList K) μ := by
    obtain ⟨f, hf, hf'⟩ := D.restrict_list e0 P
    obtain ⟨g, hg, hg'⟩ := D.restrict_list e0 K
    rw [← hf', ← hg']
    exact (iIndepFun.indepFun_finset _ _ hd ind measurable_pi_apply).comp hf hg
  exact h.integral_bilin (D.list_integrable μ P) (D.list_integrable μ K)
    (ContinuousLinearMap.mul ℝ R)

lemma factors (ind : Independent μ) (e0 : E) (L : Finset κ) :
    Factors D.S L (D.amplitude μ) := by
  classical
  intro P _ K _ hd
  have sep : ∀ p ∈ P, ∀ k ∈ K, D.o p ≠ D.o k := by
    intro p hp k hk he
    have h : D.o p ∈ sites D.S P := term_sub D.S hp (D.owns p)
    rw [he] at h
    exact disjoint_left.mp hd h (term_sub D.S hk (D.owns k))
  have d : Disjoint P K := disjoint_left.mpr (fun {p} hp hk => sep p hp p hk rfl)
  have coe : Disjoint (P : Set κ) (K : Set κ) := by exact_mod_cast d
  have eq : Set.InjOn D.o (↑(P ∪ K : Finset κ) : Set κ) ↔
      Set.InjOn D.o (P : Set κ) ∧ Set.InjOn D.o (K : Set κ) := by
    rw [coe_union, Set.injOn_union coe]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, sep⟩⟩
  have mult (X : ι → E) : D.prodList (P ∪ K) X = D.prodList P X * D.prodList K X :=
    prod_union d
  by_cases hp : Set.InjOn D.o (P : Set κ)
  · by_cases hk : Set.InjOn D.o (K : Set κ)
    · simp only [amplitude, eq, hp, hk, and_self, if_true, mult]
      exact D.disjoint_integral μ ind e0 hd
    · simp only [amplitude, eq, hk, and_false, if_false, mul_zero]
  · simp only [amplitude, eq, hp, false_and, if_false, zero_mul]

omit [DecidableEq κ] [CompleteSpace R] [BorelSpace R] [SecondCountableTopology R] in
lemma norm_amplitude (ind : Independent μ) (J : Finset κ) :
    ‖D.amplitude μ J‖ ≤ (∏ k ∈ J, D.gain k) * (∏ k ∈ J, D.w μ k) := by
  classical
  unfold amplitude
  split
  · rename_i fresh
    have h := norm_integral_le_of_norm_le
      ((D.env_integrable μ J).const_mul (∏ k ∈ J, D.gain k))
      (Filter.Eventually.of_forall (D.pointwise J))
    rw [integral_const_mul, D.envelope_product μ ind fresh] at h
    exact h
  · rw [norm_zero]
    exact mul_nonneg (prod_nonneg (fun k _ => D.positive k))
      (prod_nonneg (fun k _ => D.w_nonneg μ k))

omit [NormOneClass R] [BorelSpace R] [SecondCountableTopology R] [DecidableEq κ] in
lemma amplitude_empty : D.amplitude μ ∅ = 1 := by
  classical
  simp [amplitude, prodList]

omit [CompleteSpace R] [BorelSpace R] [SecondCountableTopology R] [DecidableEq κ]
  [NormOneClass R] [IsProbabilityMeasure μ] in
lemma amplitude_singleton (k : κ) :
    D.amplitude μ {k} = ∫ X, D.φ k X ∂μ := by
  classical
  simp [amplitude, prodList]

/-- A list of power one has zero integral by inversion. Other lists
already carry the square of s. All terms with two or more lists gain
that power pointwise, independently of the other list supports. -/
structure Small (L : Finset κ) (s : ℝ) : Prop where
  nn : 0 ≤ s
  le : s ≤ 1
  list : ∀ k ∈ L, D.gain k ≤ s
  single : ∀ k ∈ L, D.gain k ≤ s^2 ∨ (∫ X, D.φ k X ∂μ) = 0
  row : ∀ x, (∑ k ∈ L with x ∈ D.S k, D.w μ k * 4 ^ (D.S k).card) ≤ 1/4

omit [CompleteSpace R] [BorelSpace R] [SecondCountableTopology R] in
lemma family_power (ind : Independent μ) (h : D.Small μ L s) (hj : J ⊆ L) (hne : J ≠ ∅) :
    ‖D.amplitude μ J‖ ≤ s^2 * ∏ k ∈ J, D.w μ k := by
  have nn := prod_nonneg (s := J) (fun k _ => D.w_nonneg μ k)
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
  rcases (J.erase p).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · have eq : J = {p} := by rw [← insert_erase hp, h0]; rfl
    rcases h.single p (hj hp) with hs | hz
    · refine (D.norm_amplitude μ ind J).trans (mul_le_mul_of_nonneg_right ?_ nn)
      simpa [eq] using hs
    · have az : D.amplitude μ J = 0 := by rw [eq, D.amplitude_singleton, hz]
      rw [az, norm_zero]
      exact mul_nonneg (sq_nonneg _) nn
  · have residual : (∏ k ∈ (J.erase p).erase q, D.gain k) ≤ 1 := by
      apply prod_le_one (fun k _ => D.positive k)
      intro k hk
      exact (h.list k (hj (erase_subset _ _ (erase_subset _ _ hk)))).trans h.le
    have pair := mul_le_mul (h.list p (hj hp)) (h.list q (hj (erase_subset _ _ hq)))
      (D.positive q) h.nn
    refine (D.norm_amplitude μ ind J).trans (mul_le_mul_of_nonneg_right ?_ nn)
    rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ _ hq, ← mul_assoc, sq]
    exact (mul_le_mul_of_nonneg_left residual
      (mul_nonneg (D.positive p) (D.positive q))).trans (by simpa using pair)

theorem data (ind : Independent μ) (e0 : E) (h : D.Small μ L s) :
    Inputs D.S L (D.w μ) (D.amplitude μ) (s^2) where
  nonempty := fun k _ => ⟨D.o k, D.owns k⟩
  nn := fun k _ => D.w_nonneg μ k
  row := h.row
  one := D.amplitude_empty μ
  factors := D.factors μ ind e0 L
  lower := sq_nonneg _
  upper := pow_le_one₀ h.nn h.le
  major := fun _ => D.family_power μ ind h

/-- Local log estimate for the integrated finite owner expansion. -/
theorem integrated_log (ind : Independent μ) (e0 : E) (h : D.Small μ L s)
    {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let Z₀ := Z D.S L (D.amplitude μ)
    let z := Z₀ A * (Z₀ (A.erase x))⁻¹ʳ - 1
    IsUnit (Z₀ A) ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ s^2 :=
  list_log (D.data μ ind e0 h) hx

end Lists
end
end YMCS.Owner
