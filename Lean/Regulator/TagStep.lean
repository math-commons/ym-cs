import LocalRoot
import TiltProduct

/-!
# Deleting a tag in the presence of others

An index in the image of j denotes one source, not a component of a
high vector. Such indices are integrated with the product law as well.
No high coordinate will depend on them in the lattice application.
-/

namespace YMCS.TagStep
open Finset Real MeasureTheory Activities
open Occurrence OccurrenceRange Masked RootError Vertices CountableRows
noncomputable section

variable {τ ι α E Y : Type*} [DecidableEq τ] [LinearOrder ι] [Fintype ι]
  (j : τ ↪ ι)

def active (s : Finset τ) : Finset ι := by
  classical
  exact univ \ ((univ : Finset ι).filter
    fun y => ∃ i, y = j i ∧ i ∉ s)

theorem mem (s : Finset τ) (y : ι) :
    y ∈ active j s ↔ ∀ i, y = j i → i ∈ s := by
  classical
  simp [active]

theorem at_tag (s : Finset τ) (i : τ) : j i ∈ active j s ↔ i ∈ s := by
  simp [mem]

theorem erase (s : Finset τ) {i : τ} (hi : i ∉ s) :
    (active j (insert i s)).erase (j i) = active j s := by
  ext y
  rw [mem_erase,mem,mem]
  constructor
  · rintro ⟨ne,h⟩ k e
    exact (mem_insert.mp (h k e)).resolve_left fun eq => ne (eq ▸ e)
  · intro h
    exact ⟨fun eq => hi (h i eq),fun k e => mem_insert_of_mem (h k e)⟩

theorem singleton (s : Finset τ) (i : τ) :
    active j {i} ∩ active j (insert i s) = active j {i} := by
  apply inter_eq_left.mpr
  intro y h
  exact (mem _ _ _).mpr fun k e => (singleton_subset_iff.mpr (mem_insert_self i s))
    ((mem _ _ _).mp h k e)

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 1)

def Z (s : Finset τ) := actual V P μ (active j s) v

omit [DecidableEq τ] in
include dim row slack hv in
theorem nz (s : Finset τ) : Z j V P μ v s ≠ 0 :=
  (data V P μ dim row slack v hv).nz _

include dim row slack hv in
theorem small (s : Finset τ) (i : τ) (hi : i ∉ s) :
    ‖Complex.log (TiltProduct.step (Z j V P μ v) s i)‖ ≤ (P.t/P.u)^2 := by
  have hx := (at_tag j (insert i s) i).mpr (mem_insert_self i s)
  obtain ⟨a,b,h⟩ := coefficients V P μ dim row slack hx
  have eq := (h _ hv).2.2
  rw [erase j s hi] at eq
  refine le_trans (eq.norm_le_of_bounded a.hasSum ?_) b
  intro m
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((character v hv).le m)

variable [DecidableEq Y] [PseudoMetricSpace Y] {p : ι → Y}
    {D : α → ℝ} {σ R : ℝ}

structure Spacing (S : α → Finset ι) (j : τ ↪ ι) (p : ι → Y) (D : α → ℝ)
    (R : ℝ) : Prop where
  nn : ∀ a, 0 ≤ D a
  diameter : ∀ a, ∀ b ∈ S a, ∀ c ∈ S a, dist (p b) (p c) ≤ D a
  apart : ∀ i k, i ≠ k → R ≤ dist (p (j i)) (p (j k))

omit [DecidableEq τ] [Fintype ι] [Countable α] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] in
theorem from_unit (weight : ∀ a, ‖v a‖ * exp (σ * D a) ≤ 1) (B : Finset ι) :
    Change v (mask V B v) D σ 1 := by
  refine ⟨zero_le_one,weight,fun a ne => ⟨?_,weight a⟩⟩
  unfold mask at *
  split
  · next h => exact (ne (if_pos h).symm).elim
  · rfl

include dim row slack in
theorem long (L : Spacing V.S j p D R) {i : τ} {A : Finset ι} (hi : j i ∈ A)
    (m : α →₀ ℕ) (ne : power v m ≠ power (mask V (active j {i}) v) m)
    (nonzero : coeff V P μ A (j i) m ≠ 0) : R ≤ length D m := by
  classical
  let loc (a : α) := (V.S a).image p
  have inc : ∀ a, ∀ y ∈ V.S a, p y ∈ loc a :=
    fun a _ hy => mem_image_of_mem p hy
  have diam : ∀ a, ∀ y ∈ loc a, ∀ z ∈ loc a, dist y z ≤ D a := by
    intro a y hy z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact L.diameter a b hb c hc
  by_contra! short
  apply ne
  unfold power Finsupp.prod
  apply prod_congr rfl
  intro a ha
  have sub : V.S a ⊆ active j {i} := by
    intro y hy
    rw [mem]
    intro k e
    subst y
    apply mem_singleton.mpr
    by_contra nk
    have hit := term_sub loc ha (inc a (j k) hy)
    have h := diameter V P μ dim row slack hi inc L.nn diam nonzero
      (mem_insert_self _ _) (mem_insert_of_mem hit)
    exact (not_le.mpr short) ((L.apart i k (Ne.symm nk)).trans h)
  simp only [mask,if_pos sub]

include dim row slack in
theorem compare (L : Spacing V.S j p D R) (hs : 0 ≤ σ)
    (weight : ∀ a, ‖v a‖ * exp (σ*D a) ≤ 1)
    (s : Finset τ) (i : τ) (hi : i ∉ s) :
    ‖Complex.log (TiltProduct.step (Z j V P μ v) s i) -
      Complex.log (TiltProduct.term (Z j V P μ v) i)‖ ≤ exp (-(σ*R))*(P.t/P.u)^2 := by
  have hx := (at_tag j (insert i s) i).mpr (mem_insert_self i s)
  obtain ⟨u,b,h⟩ := coefficients V P μ dim row slack hx
  have e := from_unit V v weight (active j {i})
  obtain ⟨f,g⟩ := RootError.disk e hs L.nn
  have first := (h v f).2.2
  have second := (h _ g).2.2
  have dis : active j {i} ∩ active j s = active j ∅ := by
    ext x
    rw [mem_inter,mem,mem,mem]
    constructor
    · rintro ⟨a,k⟩ t he
      have eq := mem_singleton.mp (a t he)
      subst t
      exact (hi (k i he)).elim
    · intro a
      exact ⟨fun t h => (notMem_empty _ (a t h)).elim,
        fun t h => (notMem_empty _ (a t h)).elim⟩
  rw [erase j s hi] at first second
  rw [Masked.restrict,Masked.restrict,singleton,dis] at second
  refine le_trans ((first.sub second).norm_le_of_bounded
    (u.hasSum.mul_left (exp (-(σ*R)))) ?_) (mul_le_mul_of_nonneg_left b (exp_pos _).le)
  intro m
  rw [← sub_mul,norm_mul]
  by_cases o : coeff V P μ (active j (insert i s)) (j i) m = 0
  · simp [o]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases n : power v m = power (mask V (active j {i}) v) m
  · rw [n,sub_self,norm_zero]; positivity
  have reach := long j V P μ dim row slack v L hx m n o
  have keep : Change v (mask V (active j {i}) v) D (0+σ) 1 := by simpa using e
  have price := reserve keep le_rfl hs m n reach reach
  simpa using price

include dim row slack in
theorem test (L : Spacing V.S j p D R) (hs : 0 ≤ σ) (hr : 0 ≤ R)
    (weight : ∀ a, ‖v a‖ * exp (σ*D a) ≤ 1) :
    TiltProduct.Test (Z j V P μ v) ((P.t/P.u)^2) (exp (-(σ*R))*(P.t/P.u)^2) := by
  have valid := (RootError.disk (from_unit V v weight ∅) hs L.nn).1
  refine ⟨nz j V P μ dim row slack v valid,by positivity,?_,
    small j V P μ dim row slack v valid,compare j V P μ dim row slack v L hs weight⟩
  have e : exp (-(σ*R)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hr))
  have up := P.tp.trans slack
  exact (mul_le_of_le_one_left (sq_nonneg _) e).trans
    (pow_le_one₀ (div_nonneg P.tp.le up.le) ((div_le_one up).mpr slack.le))

end
end YMCS.TagStep
