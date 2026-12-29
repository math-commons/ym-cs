import Assignment

/-!
# The list data used by deletion, from high monomials

All bounds depend on the volume through the finite set of positions
only in establishing individual integrability. The row test itself
will be applied to the one-coordinate envelope.
-/

namespace YMCS.Monomials
open Finset MeasureTheory YMCS.Assignment YMCS.OrderedExp
noncomputable section

structure Data (ι α E R : Type*) [MeasurableSpace E] [MeasurableSpace R]
    [NormedCommRing R] where
  S : α → Finset ι
  H : α → Finset ι
  sub : ∀ a, H a ⊆ S a
  some : ∀ a, (H a).Nonempty
  Q : E → ℝ
  measQ : Measurable Q
  Qnn : ∀ z, 0 ≤ Q z
  B : ℝ
  Bnn : 0 ≤ B
  top : ∀ z, Q z ≤ B
  d : α → ℕ
  slot : ∀ a, Fin (d a) → ι
  mem : ∀ a j, slot a j ∈ H a
  C : α → ℝ
  Cnn : ∀ a, 0 ≤ C a
  abs : Summable (fun a => C a * B^(d a))
  term : α → (ι → E) → R
  meas : ∀ a, Measurable (term a)
  dep : ∀ a X Y, (∀ i ∈ S a, X i = Y i) → term a X = term a Y
  bound : ∀ a X, ‖term a X‖ ≤ C a * ∏ j, Q (X (slot a j))
  degree : α → ℕ
  s : ℝ
  pos : 0 < s
  small : s ≤ 1

namespace Data

variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
    [MeasurableSpace R] [NormedCommRing R] (D : Data ι α E R)

def f (e : ι) (X : ι → E) (a : α) : R :=
  Assignment.part (D.H a) D.Q e (D.term a) X

def sup (a : α) : ℝ := D.C a * D.B^(D.d a)

def factor (e : ι) (a : α) (q : ℝ) :=
  if e ∈ D.H a then D.C a * q^(D.d a) else 0

theorem factor_nn (e : ι) (a : α) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ D.factor e a q := by
  unfold factor
  split
  · exact mul_nonneg (D.Cnn a) (pow_nonneg hq _)
  · exact le_rfl

theorem factor_le (e : ι) (a : α) {q : ℝ} (hq : 0 ≤ q) (h : q ≤ D.B) :
    D.factor e a q ≤ D.sup a := by
  unfold factor sup
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h _) (D.Cnn a)
  · exact mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)

theorem assigned (e : ι) (X : ι → E) (a : α) :
    ‖D.f e X a‖ ≤ D.factor e a (D.Q (X e)) := by
  unfold f factor
  split
  · exact Assignment.dominated D.Qnn (D.slot a) (D.mem a) (D.Cnn a) (D.bound a) e X
  · next h =>
    have h0 : ¬ wins (D.H a) D.Q e X := fun he => h he.1
    rw [Assignment.part,if_neg h0,norm_zero]

def gain (w : Word α) : ℝ :=
  if w.1 = 0 ∧ D.degree (w.2 0) = 1 then D.s else D.s^2

omit [LinearOrder ι] in
lemma gain_pos (w : Word α) : 0 < D.gain w := by
  unfold gain
  split
  · exact D.pos
  · exact pow_pos D.pos _

def raw (e : ι) (w : Word α) (q : ℝ) : ℝ :=
  (((w.1+1).factorial : ℝ)⁻¹) * ∏ j, D.factor e (w.2 j) q

def envelope (e : ι) (w : Word α) (z : E) :=
  D.raw e w (D.Q z) / D.gain w

lemma env_nn (e : ι) (w : Word α) (z : E) : 0 ≤ D.envelope e w z := by
  have h := D.gain_pos w
  exact div_nonneg (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => D.factor_nn _ _ (D.Qnn z))) h.le

lemma env_meas (e : ι) (w : Word α) : Measurable (D.envelope e w) := by
  have hh (a : α) : Measurable (fun z => D.factor e a (D.Q z)) := by
    by_cases he : e ∈ D.H a
    · simp only [factor,if_pos he]
      exact measurable_const.mul (D.measQ.pow_const _)
    · simp only [factor,if_neg he]
      exact measurable_const
  exact (measurable_const.mul (univ.measurable_prod
    (fun j _ => hh (w.2 j)))).div_const _

lemma env_bounded (e : ι) (w : Word α) :
    ∃ M, ∀ z, D.envelope e w z ≤ M := by
  refine ⟨((((w.1+1).factorial : ℝ)⁻¹) * ∏ j, D.sup (w.2 j)) / D.gain w, fun z =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (D.gain_pos w).le⟩
  exact prod_le_prod (fun _ _ => D.factor_nn _ _ (D.Qnn z))
    (fun _ _ => D.factor_le _ _ (D.Qnn z) (D.top z))

variable [NormedAlgebra ℝ R]

lemma local_word (e : ι) (w : Word α) (X Y : ι → E)
    (h : ∀ i ∈ insert e (univ.biUnion fun j => D.S (w.2 j)), X i = Y i) :
    value (D.f e X) w = value (D.f e Y) w := by
  unfold value wt
  congr 1
  exact prod_congr rfl fun j _ =>
    Assignment.depends (D.sub _) D.Q e (D.dep _) X Y
      fun i hi => h i (mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩))

variable [BorelSpace R] [SecondCountableTopology R] [Countable ι]

lemma word_measurable (e : ι) (w : Word α) :
    Measurable (fun X => value (D.f e X) w) :=
  (univ.measurable_prod fun j _ =>
     Assignment.part_measurable _ D.measQ e (D.meas (w.2 j))).const_smul _

variable [NormOneClass R]

omit [BorelSpace R] [SecondCountableTopology R] [Countable ι] in
lemma word_bound (e : ι) (w : Word α) (X : ι → E) :
    ‖value (D.f e X) w‖ ≤ D.gain w * D.envelope e w (X e) := by
  unfold envelope
  rw [mul_div_cancel₀ _ (D.gain_pos w).ne',value,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((w.1+1).factorial : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => D.assigned e X _)))
    (by positivity)

def lists : Owner.Lists ι (ι × Word α) E R where
  S := fun k => insert k.1 (univ.biUnion fun j => D.S (k.2.2 j))
  o := Prod.fst
  owns := fun _ => mem_insert_self _ _
  φ := fun k X => value (D.f k.1 X) k.2
  depends := fun k => D.local_word k.1 k.2
  meas := fun k => D.word_measurable k.1 k.2
  b := fun k => D.envelope k.1 k.2
  measurable_b := fun _ => D.env_meas _ _
  nn := fun _ => D.env_nn _ _
  bounded := fun _ => D.env_bounded _ _
  gain := fun k => D.gain k.2
  positive := fun k => (D.gain_pos k.2).le
  dominated := fun k X => D.word_bound k.1 k.2 X

def form : Form D.lists where
  S := D.S
  f := D.f
  b := D.sup
  abs := D.abs
  nn := fun a => mul_nonneg (D.Cnn a) (pow_nonneg D.Bnn _)
  dom := fun e X a => (D.assigned e X a).trans (D.factor_le e a (D.Qnn _) (D.top _))
  owner := fun _ => rfl
  supp := fun _ _ => rfl
  coeff := fun _ _ _ => rfl

def sum (A : Finset ι) (X : ι → E) : R :=
  ∑' a, if D.S a ⊆ A then D.term a X else 0

variable [CompleteSpace R]

theorem exponent_eq (A : Finset ι) (X : ι → E) :
    exponent D.form A X = D.sum A X := by
  have sm (i : ι) (_hi : i ∈ A) : Summable (restrict D.form A i X) :=
    D.abs.of_norm_bounded (restrict_bound D.form i X)
  unfold exponent OrderedExp.part sum
  rw [← Summable.tsum_finsetSum sm]
  refine tsum_congr fun a => ?_
  change (∑ i ∈ A, if i ∈ A ∧ D.S a ⊆ A then D.f i X a else 0) = _
  split
  · next h =>
    refine (sum_congr rfl fun i hi => if_pos (And.intro hi h)).trans ?_
    exact Assignment.reconstruct (D.some a) (Subset.trans (D.sub a) h) D.Q (D.term a) X
  · next h => simp [h]

structure Parity (μ : Measure (ι → E)) where
  neg : (ι → E) → (ι → E)
  sym : MeasurePreserving neg μ μ
  emb : MeasurableEmbedding neg
  unchanged : ∀ X i, D.Q (neg X i) = D.Q (X i)
  sign : ∀ a, D.degree a = 1 → ∀ X, D.term a (neg X) = -D.term a X

omit [CompleteSpace R] in
lemma vanish {μ : Measure (ι → E)} (hp : D.Parity μ) (i : ι)
    (w : Fin 1 → α) (ho : D.degree (w 0) = 1) :
    (∫ X, D.lists.φ (i,⟨0,w⟩) X ∂μ) = 0 := by
  change (∫ X, value (D.f i X) ⟨0,w⟩ ∂μ) = 0
  simpa [value,wt,f] using
    Assignment.odd hp.sym hp.emb hp.unchanged (hp.sign _ ho) (D.H (w 0)) i

variable [DecidableEq (ι × Word α)]

def Rows (μ : Measure (ι → E)) : Prop :=
  ∀ (L : Finset (ι × Word α)) (x : ι),
    (∑ k ∈ L with x ∈ D.lists.S k, D.lists.w μ k * 4 ^ (D.lists.S k).card) ≤ 1/4

omit [DecidableEq (ι × Word α)] [CompleteSpace R] in
theorem small_lists {μ : Measure (ι → E)} (hp : D.Parity μ) (hr : D.Rows μ)
    (L : Finset (ι × Word α)) : D.lists.Small μ L D.s := by
  have sq : D.s^2 ≤ D.s := by
    nlinarith [mul_nonneg D.pos.le (sub_nonneg.mpr D.small)]
  refine ⟨D.pos.le,D.small,?_,?_,hr L⟩
  · intro k _
    change D.gain k.2 ≤ D.s
    unfold gain
    split
    · exact le_rfl
    · exact sq
  · rintro ⟨i,n,w⟩ _
    by_cases h : n = 0 ∧ D.degree (w 0) = 1
    · obtain ⟨rfl,h⟩ := h
      exact Or.inr (D.vanish hp i w h)
    · exact Or.inl (le_of_eq (if_neg h))

open scoped Ring

theorem actual [Countable (ι × Word α)] [NormedAlgebra ℚ R]
    {μ : Measure (ι → E)} [IsProbabilityMeasure μ] (hp : D.Parity μ) (hr : D.Rows μ)
    (ind : Owner.Lists.Independent μ) (e0 : E) {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂μ
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ D.s^2 := by
  simpa only [D.exponent_eq] using
    exponential_log μ D.form ind e0 (D.small_lists hp hr) hx

end Data
end
end YMCS.Monomials
