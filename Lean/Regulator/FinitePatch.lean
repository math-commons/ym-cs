import Isolation

/-!
Independence for the truncated alphabet of the actual high integral.
At a disjoint split one entire factor cancels from a deleted ratio.
-/

namespace YMCS.FinitePatch
open Occurrence Isolation CountableRows Vertices Activities MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

def field (B : Finset ι) (J : Finset α) (u : α → ℂ) (X : ι → E) : ℂ :=
  Complex.exp (∑ a ∈ J, if V.S a ⊆ B then u a * V.term P X a else 0)

omit [Fintype ι] [DecidableEq α] [BorelSpace E] in
theorem merge (B : Finset ι) {J K : Finset α} [DecidableEq α] (h : Disjoint J K)
    (u : α → ℂ) (X : ι → E) :
    field V P B (J ∪ K) u X = field V P B J u X * field V P B K u X := by
  simp only [field,sum_union h,Complex.exp_add]

omit [DecidableEq α] in
theorem restrict (row : Row V P) (B : Finset ι) (J : Finset α) (u : α → ℂ) :
    ∃ f : (↥(sites V.S J) → E) → ℂ, Measurable f ∧
      (fun X : ι → E => f (fun i => X i)) = field V P B J u := by
  let D := V.family P (fixed V P row)
  let S := sites V.S J
  let fill : (↥S → E) → (ι → E) := fun U i => if h : i ∈ S then U ⟨i,h⟩ else 0
  have hm : Measurable fill := by
    refine measurable_pi_lambda _ ?_
    intro i
    by_cases h : i ∈ S
    · simp only [fill,dif_pos h]; exact measurable_pi_apply _
    · simp only [fill,dif_neg h]; exact measurable_const
  have meas : Measurable (field V P B J u) := by
    apply Measurable.cexp
    apply Finset.measurable_sum
    intro a _
    split
    · exact measurable_const.mul (D.meas a)
    · exact measurable_const
  refine ⟨field V P B J u ∘ fill,meas.comp hm,?_⟩
  funext X
  simp only [Function.comp_apply,field]
  congr 1
  apply sum_congr rfl
  intro a ha
  split
  · congr 1
    apply D.dep
    intro i hi
    have h : i ∈ S := term_sub V.S ha hi
    simp only [fill,dif_pos h]
  · rfl

variable (μ : Measure E)

omit [BorelSpace E] in
theorem finite (B : Finset ι) (J : Finset α) (u : α → ℂ) :
    actual V P μ B (keep J u) =
      ∫ X, field V P B J u X ∂Conditioned.product μ (P.δ/P.t) := by
  unfold actual field
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  dsimp only
  rw [tsum_eq_sum (s := J)]
  · congr 1
    apply sum_congr rfl
    intro i hi
    rw [keep,if_pos hi]
  · intro i hi
    simp [keep,hi]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

theorem factor (row : Row V P) (B : Finset ι) {J K : Finset α}
    (h : Disjoint J K) (hd : Disjoint (sites V.S J) (sites V.S K)) (u : α → ℂ)
    (left : actual V P μ B (keep J u) ≠ 0) (right : actual V P μ B (keep K u) ≠ 0) :
    actual V P μ B (keep (J ∪ K) u) =
      actual V P μ B (keep J u) * actual V P μ B (keep K u) := by
  let r := P.δ/P.t
  let ν := Conditioned.product (ι := ι) μ r
  letI := Conditioned.prob μ (show 0 < r from div_pos (P.tp.trans_le P.td) P.tp)
  have ind : Owner.Lists.Independent ν :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => Conditioned.law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have independent : IndepFun (field V P B J u) (field V P B K u) ν := by
    obtain ⟨f,hf,hf'⟩ := restrict V P row B J u
    obtain ⟨g,hg,hg'⟩ := restrict V P row B K u
    rw [← hf',← hg']
    exact (iIndepFun.indepFun_finset _ _ hd ind measurable_pi_apply).comp hf hg
  rw [finite] at left right
  have intJ : Integrable (field V P B J u) ν := by
    by_contra bad
    exact left (integral_undef bad)
  have intK : Integrable (field V P B K u) ν := by
    by_contra bad
    exact right (integral_undef bad)
  simp_rw [finite,merge V P B h]
  exact independent.integral_bilin intJ intK (ContinuousLinearMap.mul ℝ ℂ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem outside {B : Finset ι} {x : ι} {K : Finset α} (miss : x ∉ sites V.S K)
    (u : α → ℂ) :
    actual V P μ (B.erase x) (keep K u) = actual V P μ B (keep K u) := by
  rw [finite,finite]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  simp only [field]
  congr 1
  apply sum_congr rfl
  intro i hi
  have e : V.S i ⊆ B.erase x ↔ V.S i ⊆ B := by
    refine ⟨fun h => h.trans (erase_subset _ _),fun h k hk => mem_erase.mpr ⟨?_,h hk⟩⟩
    rintro rfl
    exact miss (term_sub V.S hi hk)
  simp only [e]

variable [Countable α]

theorem vanishes (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B)
    {m : α →₀ ℕ} {J K : Finset α} (cover : m.support = J ∪ K)
    (h : Disjoint J K) (hn : K.Nonempty) (hd : Disjoint (sites V.S J) (sites V.S K))
    (miss : x ∉ sites V.S K) :
    coeff V P μ B x m = 0 := by
  obtain ⟨sn,_,eval⟩ := coefficients V P μ dim row slack hx
  have bad : ¬m.support ⊆ J := by
    obtain ⟨a,ha⟩ := hn
    rw [cover]
    exact fun sub => disjoint_left.mp h (sub (mem_union_right J ha)) ha
  let f := fun u => Complex.log (actual V P μ B u / actual V P μ (B.erase x) u)
  apply same (f := f) sn (fun u hu => (eval u hu).2.2) _ m cover.le bad
  intro u hu
  have a := eval _ (disk J u hu)
  have b := eval _ (disk K u hu)
  dsimp [f]
  rw [factor V P μ row B h hd u a.1 b.1,
      factor V P μ row (B.erase x) h hd u a.2.1 b.2.1,outside V P μ miss u,
      mul_div_mul_right _ _ b.1]

theorem reached (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B)
    {m : α →₀ ℕ} (nz : coeff V P μ B x m ≠ 0) : Reached V.S m.support {x} := by
  intro C hc closed
  let J := m.support.filter fun a => V.S a ⊆ C
  let K := m.support \ J
  have inC : sites V.S J ⊆ C := by
    intro i hi
    obtain ⟨a,ha,ht⟩ := mem_sites.mp hi
    exact (mem_filter.mp ha).2 ht
  have outsideC : Disjoint C (sites V.S K) := by
    refine disjoint_left.mpr ?_
    intro i hi ht
    obtain ⟨a,ha,hj⟩ := mem_sites.mp ht
    have t := mem_sdiff.mp ha
    exact t.2 (mem_filter.mpr ⟨t.1,closed a t.1 i hj hi⟩)
  have cover : m.support = J ∪ K := (union_sdiff_of_subset (filter_subset _ _)).symm
  have split : Disjoint J K := disjoint_left.mpr fun _ hy hk => (mem_sdiff.mp hk).2 hy
  by_cases h : K.Nonempty
  · exact (nz (vanishes V P μ dim row slack hx cover split h
      (outsideC.mono_left inC) (disjoint_left.mp outsideC (hc (mem_singleton_self _))))).elim
  · rw [not_nonempty_iff_eq_empty.mp h,union_empty] at cover
    rwa [cover]

theorem nonempty (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) {B : Finset ι} {x : ι} (hx : x ∈ B)
    {m : α →₀ ℕ} (nz : coeff V P μ B x m ≠ 0) : m.support.Nonempty := by
  by_contra hn
  have z := not_nonempty_iff_eq_empty.mp hn
  obtain ⟨_,_,eval⟩ := coefficients V P μ dim row slack hx
  let u := keep (∅ : Finset α) (fun _ => 1)
  obtain ⟨h,_,s⟩ := eval u (disk _ _ (fun _ => norm_one))
  have same : actual V P μ (B.erase x) u = actual V P μ B u :=
    outside V P μ (by simp) _
  rw [same,div_self h,Complex.log_one] at s
  have unit : power u m = 1 := by simp [power,Finsupp.prod,z]
  have one := s.tsum_eq
  rw [tsum_eq_single m,unit,one_mul] at one
  · exact nz one
  · intro j hj
    have miss : ¬j.support ⊆ ∅ := by
      intro he
      exact hj (by
        rw [Finsupp.support_eq_empty.mp z]
        exact Finsupp.support_eq_empty.mp (subset_empty.mp he))
    unfold u
    rw [project,if_neg miss,zero_mul]

end
end YMCS.FinitePatch
