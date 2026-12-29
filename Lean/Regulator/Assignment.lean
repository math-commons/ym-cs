import OrderedExp

/-!
# Assignment of a monomial to one high coordinate

Dummy indices may occur in a support S but only the set H of high
indices participates in the maximum. Ties, including ties at Q=1,
are resolved by the least index.
-/

namespace YMCS.Assignment

open MeasureTheory Finset
noncomputable section

variable {ι E R : Type*} [LinearOrder ι]

def wins (H : Finset ι) (Q : E → ℝ) (e : ι) (X : ι → E) : Prop :=
  e ∈ H ∧ ∀ j ∈ H, Q (X j) < Q (X e) ∨ (Q (X j) = Q (X e) ∧ e ≤ j)

lemma largest {H : Finset ι} {Q : E → ℝ} {e : ι} {X : ι → E}
    (w : wins H Q e X) {j : ι} (hj : j ∈ H) : Q (X j) ≤ Q (X e) :=
  (w.2 j hj).elim LT.lt.le (fun h => h.1.le)

theorem unique {H : Finset ι} (hh : H.Nonempty) (Q : E → ℝ) (X : ι → E) :
    ∃! e, wins H Q e X := by
  obtain ⟨i,hi,hw⟩ := H.exists_max_image (fun j => Q (X j)) hh
  let A := H.filter (fun j => Q (X j) = Q (X i))
  have ha : A.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let e := A.min' ha
  obtain ⟨he,heq⟩ := mem_filter.mp (show e ∈ A from min'_mem _ ha)
  have hew : wins H Q e X := by
    refine ⟨he,fun j hj => ?_⟩
    rw [heq]
    exact (hw j hj).lt_or_eq.imp_right fun h =>
      ⟨h,min'_le _ _ (mem_filter.mpr ⟨hj,h⟩)⟩
  refine ⟨e,hew,fun j hj => ?_⟩
  have same := (largest hj he).antisymm (largest hew hj.1)
  exact le_antisymm ((hj.2 e he).resolve_left (not_lt.mpr same.ge)).2
    ((hew.2 j hj.1).resolve_left (not_lt.mpr same.le)).2

lemma local_choice {H : Finset ι} {X Y : ι → E} (Q : E → ℝ) (e : ι)
    (agree : ∀ i ∈ H, Q (X i) = Q (Y i)) :
    wins H Q e X ↔ wins H Q e Y := by
  unfold wins
  by_cases he : e ∈ H
  · apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    by_cases hj : j ∈ H
    · rw [agree j hj,agree e he]
    · simp [hj]
  · simp [he]

theorem event [MeasurableSpace E] [Countable ι] (H : Finset ι)
    {Q : E → ℝ} (hq : Measurable Q) (e : ι) :
    MeasurableSet {X | wins H Q e X} := by
  have mu (i : ι) : Measurable (fun X : ι → E => Q (X i)) :=
    hq.comp (measurable_pi_apply i)
  simp only [wins, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_)
  exact (measurableSet_lt (mu j) (mu e)).union
    ((measurableSet_eq_fun (mu j) (mu e)).inter (MeasurableSet.const _))

open scoped Classical in
def part [Zero R] (H : Finset ι) (Q : E → ℝ) (e : ι) (f : (ι → E) → R) (X : ι → E) : R :=
  if wins H Q e X then f X else 0

theorem reconstruct [AddCommMonoid R] {A H : Finset ι} (h : H.Nonempty)
    (sub : H ⊆ A) (Q : E → ℝ) (f : (ι → E) → R) (X : ι → E) :
    ∑ e ∈ A, part H Q e f X = f X := by
  obtain ⟨i,hi,rest⟩ := unique h Q X
  rw [sum_eq_single_of_mem i (sub hi.1)]
  · exact if_pos hi
  · exact fun j _ hj => if_neg (fun h => hj (rest j h))

lemma part_measurable [Countable ι] [MeasurableSpace E] [MeasurableSpace R] [Zero R]
    (H : Finset ι) {Q : E → ℝ} (hq : Measurable Q) (e : ι)
    {f : (ι → E) → R} (hf : Measurable f) :
    Measurable (part H Q e f) := Measurable.ite (event H hq e) hf measurable_const

theorem depends [Zero R] {H S : Finset ι} (sub : H ⊆ S)
    (Q : E → ℝ) (e : ι) {f : (ι → E) → R}
    (dep : ∀ X Y, (∀ i ∈ S, X i = Y i) → f X = f Y) (X Y : ι → E)
    (eq : ∀ i ∈ S, X i = Y i) : part H Q e f X = part H Q e f Y := by
  have hh := local_choice (X := X) (Y := Y) Q e (H := H)
    (fun i hi => congrArg Q (eq i (sub hi)))
  unfold part
  by_cases h : wins H Q e X
  · rw [if_pos h,if_pos (hh.mp h),dep X Y eq]
  · rw [if_neg h,if_neg (hh.not.mp h)]

theorem dominated [SeminormedAddCommGroup R] {H : Finset ι} {Q : E → ℝ}
    (nn : ∀ z, 0 ≤ Q z) {d : ℕ} (slots : Fin d → ι) (mem : ∀ j, slots j ∈ H)
    {a : ℝ} (ha : 0 ≤ a) {f : (ι → E) → R}
    (bd : ∀ X, ‖f X‖ ≤ a * ∏ j, Q (X (slots j))) (e : ι) (X : ι → E) :
    ‖part H Q e f X‖ ≤ a * Q (X e)^d := by
  unfold part
  split
  · next he =>
    refine (bd X).trans (mul_le_mul_of_nonneg_left ?_ ha)
    simpa using (prod_le_prod (s := (univ : Finset (Fin d)))
      (f := fun j => Q (X (slots j))) (g := fun _ => Q (X e))
      (fun _ _ => nn _) (fun j _ => largest he (mem j)))
  · rw [norm_zero]
    exact mul_nonneg ha (pow_nonneg (nn _) _)

theorem odd [MeasurableSpace E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {μ : Measure (ι → E)} {neg : (ι → E) → (ι → E)}
    (sym : MeasurePreserving neg μ μ) (emb : MeasurableEmbedding neg)
    {Q : E → ℝ} (unchanged : ∀ X i, Q (neg X i) = Q (X i))
    {f : (ι → E) → R} (sign : ∀ X, f (neg X) = -f X)
    (H : Finset ι) (e : ι) : ∫ X, part H Q e f X ∂μ = 0 := by
  have flip (X : ι → E) : part H Q e f (neg X) = - part H Q e f X := by
    have hh := local_choice (X := neg X) (Y := X) Q e (H := H)
      (fun i _ => unchanged X i)
    unfold part
    by_cases h : wins H Q e X
    · rw [if_pos h,if_pos (hh.mpr h),sign]
    · rw [if_neg h,if_neg (hh.not.mpr h),neg_zero]
  have zero := sym.integral_comp emb (part H Q e f)
  simp only [flip, integral_neg] at zero
  have dbl : (2 : ℝ) • (∫ X, part H Q e f X ∂μ) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp zero
  exact (smul_eq_zero.mp dbl).resolve_left (by norm_num)

end
end YMCS.Assignment
