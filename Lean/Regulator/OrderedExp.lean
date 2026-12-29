import OwnerLimit
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
open Filter NormedSpace
open scoped Topology

/-!
# Recovering the exponential from ordered lists

This is the identification at fixed cutoff and fixed box. Its majorant
may depend on both. Uniform estimates on the logarithm come separately
from the integrated one-coordinate envelopes in Owner.
-/

namespace YMCS.OrderedExp

open Finset
noncomputable section

variable {α R : Type*} [NormedCommRing R] [CompleteSpace R]

abbrev Word (α : Type*) := Σ n : ℕ, Fin (n+1) → α

def wt (f : α → R) {n : ℕ} (w : Fin n → α) := ∏ i : Fin n, f (w i)

lemma power {f : α → R} {x : R} (h : HasSum f x) (abs : Summable (fun a => ‖f a‖))
    (n : ℕ) :
    HasSum (wt f (n := n)) (x^n) ∧ Summable (fun w : Fin n → α => ‖wt f w‖) := by
  induction n with
  | zero =>
    refine ⟨?_, (hasSum_unique _).summable⟩
    simpa [wt] using hasSum_unique (wt f (n := 0))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    have eq (w : α × (Fin n → α)) : wt f (e w) = f w.1 * wt f w.2 := by
      simp [wt, e, Fin.prod_univ_succ]
    have hs := abs.mul_of_nonneg ih.2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hn : Summable (fun w : α × (Fin n → α) => ‖wt f (e w)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun w => by rw [eq]; exact norm_mul_le _ _) hs
    rw [pow_succ']
    refine ⟨e.hasSum_iff.mp ?_,e.summable_iff.mp hn⟩
    exact (h.mul ih.1 (summable_mul_of_summable_norm abs ih.2)).congr_fun eq

variable [NormedAlgebra ℝ R] [NormOneClass R]

def value (f : α → R) (w : Word α) : R :=
  (((w.1+1).factorial : ℝ)⁻¹) • wt f w.2

omit [NormOneClass R] in
lemma shifted (x : R) :
    HasSum (fun n : ℕ => (((n+1).factorial : ℝ)⁻¹) • x^(n+1)) (exp x - 1) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) x)

theorem majorant {b : α → ℝ} {B : ℝ} (nn : ∀ a, 0 ≤ b a) (hb : HasSum b B) :
    HasSum (value b) (exp B - 1) := by
  have hn : Summable (fun a => ‖b a‖) := by
    simp_rw [Real.norm_of_nonneg (nn _)]
    exact hb.summable
  have rows (n : ℕ) : HasSum (fun w => value b ⟨n, w⟩)
      (((n+1).factorial : ℝ)⁻¹ • B^(n+1)) :=
    (power hb hn (n+1)).1.const_smul _
  apply (shifted B).sigma_of_hasSum rows
  have np (w : Word α) : 0 ≤ value b w := by
    unfold value wt
    rw [smul_eq_mul]
    exact mul_nonneg (by positivity) (prod_nonneg (fun i _ => nn _))
  rw [summable_sigma_of_nonneg np]
  refine ⟨fun n => (rows n).summable, ?_⟩
  simp_rw [(rows _).tsum_eq]
  exact (shifted B).summable

omit [CompleteSpace R] in
theorem dominated {f : α → R} {b : α → ℝ} (hb : ∀ a, ‖f a‖ ≤ b a)
    (w : Word α) : ‖value f w‖ ≤ value b w := by
  unfold value wt
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((↑(w.1+1).factorial : ℝ))⁻¹),
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hb _))

theorem ordered {f : α → R} {x : R} (h : HasSum f x)
    (abs : Summable (fun a => ‖f a‖)) :
    HasSum (value f) (exp x - 1) := by
  apply (shifted x).sigma_of_hasSum
  · intro n
    exact (power h abs (n+1)).1.const_smul _
  · apply (majorant (fun a => norm_nonneg (f a)) abs.hasSum).summable.of_norm_bounded
    exact dominated (fun _ => le_rfl)


variable {ι E : Type*} [DecidableEq ι] [DecidableEq (ι × Word α)]
    [MeasurableSpace E] [MeasurableSpace R]

open YMCS.Owner YMCS.OwnerLimit
open MeasureTheory

def atOwner (i : ι) (g : Word α → R) (p : ι × Word α) : R :=
  if p.1 = i then g p.2 else 0

omit [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [DecidableEq (ι × Word α)] [MeasurableSpace R] in
lemma single {g : Word α → R} {y : R} (i : ι) (h : HasSum g y) :
    HasSum (atOwner i g) y := by
  have hi : Function.Injective (fun w : Word α => (i,w)) := fun _ _ h => (Prod.mk.inj h).2
  apply (hi.hasSum_iff ?_).mp
  · simpa [Function.comp_def,atOwner] using h
  · rintro ⟨j,w⟩ hn
    have ne : j ≠ i := by
      rintro rfl
      exact hn ⟨w,rfl⟩
    simp [atOwner,ne]

variable (D : Lists ι (ι × Word α) E R)

/-- Monomial contributions at one owner, including their assignment
indicators. Values may vanish for words incompatible with the owner.
The one majorant b can depend on the box and physical balls. -/
structure Assigned (A : Finset ι) (p : ι → (ι → E) → R) where
  f : ι → (ι → E) → α → R
  b : α → ℝ
  abs : Summable b
  nn : ∀ a, 0 ≤ b a
  dom : ∀ i X a, ‖f i X a‖ ≤ b a
  sum : ∀ i ∈ A, ∀ X, HasSum (f i X) (p i X)
  owner : ∀ k, D.o k = k.1
  kept : ∀ i w X, (if D.S (i,w) ⊆ A then D.φ (i,w) X else 0) = value (f i X) w

variable {D} {A : Finset ι} {p : ι → (ι → E) → R}

omit [NormOneClass R] [CompleteSpace R] [DecidableEq (ι × Word α)] in
lemma partial_words (h : Assigned D A p) (L : Finset (ι × Word α)) (i : ι) (X : ι → E) :
    pieces D A L i X = 1 + ∑ k ∈ L, atOwner i (value (h.f i X)) k := by
  unfold pieces OwnerProduct.coord keep
  rw [sum_filter, sum_filter]
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨j,w⟩ _
  simp only [h.owner,atOwner]
  by_cases hi : j = i
  · subst j
    simpa using h.kept i w X
  · simp [hi]

omit [MeasurableSpace R] [CompleteSpace R] [DecidableEq (ι × Word α)] in
lemma atOwner_bound {f : α → R} {b : α → ℝ} (hb : ∀ a, ‖f a‖ ≤ b a)
    (i : ι) (w : ι × Word α) :
    ‖atOwner i (value f) w‖ ≤ atOwner i (value b) w := by
  unfold atOwner
  split
  · exact dominated hb w.2
  · simp

omit [DecidableEq (ι × Word α)] in
theorem actual (h : Assigned D A p) :
    Expansion D A (fun i X => exp (p i X)) := by
  constructor
  · refine ⟨exp (∑' a, h.b a), ?_⟩
    intro L i X
    rw [partial_words h]
    have hs := single i (majorant h.nn h.abs.hasSum)
    have dom := atOwner_bound (h.dom i X) i
    have nn (k : ι × Word α) : 0 ≤ atOwner i (value h.b) k :=
      (norm_nonneg _).trans (dom k)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    have lt := (norm_sum_le L _).trans ((sum_le_sum (fun k _ => dom k)).trans
      (hs.summable.sum_le_tsum _ (fun k _ => nn k)))
    rw [hs.tsum_eq] at lt
    linarith
  · intro i hi X
    simp_rw [partial_words h]
    have habs := Summable.of_nonneg_of_le (fun a => norm_nonneg (h.f i X a))
      (h.dom i X) h.abs
    have hs := single i (ordered (h.sum i hi X) habs)
    change Tendsto _ atTop _ at hs
    simpa using (tendsto_const_nhds (x := (1 : R))).add hs


/-- At a fixed field the owner assignment is represented by functions
f i X a (zero when the owner is different). Assignments do not change
when a label outside A is deleted. -/
structure Form (D : Lists ι (ι × Word α) E R) where
  S : α → Finset ι
  f : ι → (ι → E) → α → R
  b : α → ℝ
  abs : Summable b
  nn : ∀ a, 0 ≤ b a
  dom : ∀ i X a, ‖f i X a‖ ≤ b a
  owner : ∀ k, D.o k = k.1
  supp : ∀ i w, D.S (i,w) = insert i (univ.biUnion (fun j => S (w.2 j)))
  coeff : ∀ i w X, D.φ (i,w) X = value (f i X) w

def restrict (h : Form D) (A : Finset ι) (i : ι) (X : ι → E) (a : α) : R :=
  if i ∈ A ∧ h.S a ⊆ A then h.f i X a else 0

def part (h : Form D) (A : Finset ι) (i : ι) (X : ι → E) :=
  ∑' a, restrict h A i X a

def exponent (h : Form D) (A : Finset ι) (X : ι → E) := ∑ i ∈ A, part h A i X

omit [CompleteSpace R] [NormOneClass R] [DecidableEq (ι × Word α)] in
lemma restrict_bound (h : Form D) (i : ι) (X : ι → E) (a : α) :
    ‖restrict h A i X a‖ ≤ h.b a := by
  unfold restrict
  split
  · exact h.dom i X a
  · rw [norm_zero]
    exact h.nn a

omit [NormOneClass R] [DecidableEq (ι × Word α)] in
def assign (h : Form D) (A : Finset ι) : Assigned D A (part h A) where
  f := restrict h A
  b := h.b
  abs := h.abs
  nn := h.nn
  dom := restrict_bound h
  sum := fun i _ X => (h.abs.of_norm_bounded (restrict_bound h i X)).hasSum
  owner := h.owner
  kept := by
    intro i w X
    have test : D.S (i,w) ⊆ A ↔ ∀ j, i ∈ A ∧ h.S (w.2 j) ⊆ A := by
      rw [h.supp, insert_subset_iff, biUnion_subset_iff_forall_subset]
      simp
      exact ⟨fun g j => ⟨g.1, g.2 j⟩, fun g => ⟨(g 0).1, fun j => (g j).2⟩⟩
    rw [h.coeff]
    split
    · next ok =>
      simp only [value,wt]
      congr 1
      exact prod_congr rfl (fun j _ => (if_pos ((test.mp ok) j)).symm)
    · next no =>
      rw [test] at no
      obtain ⟨j,hj⟩ := not_forall.mp no
      have z : restrict h A i X (w.2 j) = 0 := if_neg hj
      have zp : ∏ k, restrict h A i X (w.2 k) = 0 := prod_eq_zero (mem_univ j) z
      simp [value,wt,zp]

open scoped Ring

/-- The log estimate for the two actual integrals with all or with
one fewer index. No convergence assumption on list sums remains. -/
theorem exponential_log [BorelSpace R] [SecondCountableTopology R]
    [Countable (ι × Word α)] [NormedAlgebra ℚ R]
    (μ : Measure (ι → E)) [IsProbabilityMeasure μ] (h : Form D)
    (ind : Lists.Independent μ) (e0 : E)
    {s : ℝ} (small : ∀ L, D.Small μ L s) {x : ι} (hx : x ∈ A) :
    let I := ∫ X, exp (exponent h A X) ∂μ
    let J := ∫ X, exp (exponent h (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ s^2 := by
  simpa only [exponent,NormedSpace.exp_sum] using
    integral_log D μ ind e0 small hx (actual (assign h A)) (actual (assign h (A.erase x)))

end

end YMCS.OrderedExp
