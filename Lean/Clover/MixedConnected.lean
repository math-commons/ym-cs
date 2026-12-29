import MixedOccurrence
import OccurrenceRange
/-!
# Connected support and diameter at a fixed cutoff

We reuse the corresponding upstream constructions with the mixed row
estimate. All supports, coefficients, values and integrals are unchanged.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open FinitePatch
open Occurrence Isolation CountableRows Vertices Activities MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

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
    obtain ⟨f,hf,hf'⟩ := Mixed.restrict V P row B J u
    obtain ⟨g,hg,hg'⟩ := Mixed.restrict V P row B K u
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
  rw [Mixed.factor V P μ row B h hd u a.1 b.1,
      Mixed.factor V P μ row (B.erase x) h hd u a.2.1 b.2.1,outside V P μ miss u,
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


end
open OccurrenceRange Occurrence CountableRows Vertices Activities MeasureTheory Finset
noncomputable section
variable {ι α Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] {S : α → Finset ι} {J : Finset α}
    {x : ι} {p : ι → Y} {L : α → Finset Y}
variable [PseudoMetricSpace Y] {D : α → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
  {B : Finset ι} (hx : x ∈ B)
  (inc : ∀ a, ∀ i ∈ V.S a, p i ∈ L a) (nn : ∀ j, 0 ≤ D j)
  (diam : ∀ j, ∀ z ∈ L j, ∀ w ∈ L j, dist z w ≤ D j)

include dim row slack hx inc nn diam in
theorem diameter {m : α →₀ ℕ} (nz : coeff V P μ B x m ≠ 0)
    {a b : Y} (ha : a ∈ insert (p x) (sites L m.support))
    (hb : b ∈ insert (p x) (sites L m.support)) :
    dist a b ≤ length D m := by
  have reach := Mixed.reached V P μ dim row slack hx nz
  have used : ∀ a ∈ m.support, (V.S a).Nonempty :=
    fun a _ => ⟨_,V.incl a ⟨0,V.count a⟩⟩
  exact (pair (record reach used inc) nn diam ha hb).trans (count nn m)

#print axioms reached
#print axioms diameter
end
end YMCS.Mixed
