import Owner
import ListLimit
import OwnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Identifying the limiting sum with an ordinary integral

At one fixed lattice there can be infinitely many different ordered
lists. An owner sum converges to its exponential on the physical balls.
Here we pass to the integral, using a box-dependent bound only in this
identification. The local log estimate retains the original power gain.
-/

open Filter Finset MeasureTheory YMCS.Activities YMCS.Owner YMCS.OwnerProduct
open scoped Ring Topology

namespace YMCS.OwnerLimit

variable {ι κ E R : Type*} [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace E] [NormedCommRing R] [NormOneClass R]
  [NormedAlgebra ℝ R] [CompleteSpace R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

noncomputable section

variable (D : Lists ι κ E R) (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
  {A : Finset ι} {x : ι} {s : ℝ}

def keep (A : Finset ι) (L : Finset κ) := L.filter (fun k => D.S k ⊆ A)

def pieces (A : Finset ι) (L : Finset κ) (i : ι) (X : ι → E) : R :=
  coord D.o (fun k => D.φ k X) (keep D A L) i

def approx (A : Finset ι) (L : Finset κ) (X : ι → E) : R := ∏ i ∈ A, pieces D A L i X

omit [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] [BorelSpace R]
    [SecondCountableTopology R] [DecidableEq κ] in
lemma allowed (A : Finset ι) (L : Finset κ) :
    families D.S L A = (keep D A L).powerset := by
  ext J
  rw [mem_families, mem_powerset]
  constructor
  · rintro ⟨hl,ha⟩ k hk
    exact mem_filter.mpr ⟨hl hk, (term_sub D.S hk).trans ha⟩
  · intro h
    exact ⟨fun _ hk => (mem_filter.mp (h hk)).1,
      biUnion_subset.mpr (fun _ hk => (mem_filter.mp (h hk)).2)⟩

omit [CompleteSpace R] [NormedAlgebra ℝ R] [BorelSpace R]
    [SecondCountableTopology R] [NormOneClass R] in
lemma partial_expansion (A : Finset ι) (L : Finset κ) (X : ι → E) :
    approx D A L X = ∑ P ∈ families D.S L A, take D.o (fun k => D.φ k X) P := by
  rw [allowed D]
  exact (sorted D.o (fun k => D.φ k X) (keep D A L) (A := A)
    (fun k hk => (show D.S k ⊆ A from (mem_filter.mp hk).2) (D.owns k))).symm

omit [CompleteSpace R] in
lemma finite_integral (A : Finset ι) (L : Finset κ) :
    (∫ X, approx D A L X ∂μ) = Z D.S L (D.amplitude μ) A := by
  classical
  let f := fun P (X : ι → E) => take D.o (fun k => D.φ k X) P
  have int (P : Finset κ) : Integrable (f P) μ := by
    by_cases h : Set.InjOn D.o (P : Set κ)
    · simp only [f, take, if_pos h]
      exact D.list_integrable μ P
    · simp only [f, take, if_neg h]
      exact integrable_zero _ _ _
  have eq (P : Finset κ) : (∫ X, f P X ∂μ) = D.amplitude μ P := by
    by_cases h : Set.InjOn D.o (P : Set κ)
    · simp only [Lists.amplitude, f, take, Lists.prodList, if_pos h]
    · simp only [Lists.amplitude, f, take, if_neg h, integral_zero]
  simp_rw [partial_expansion D A L]
  exact (integral_finsetSum (families D.S L A) (f := f) (fun P _ => int P)).trans
    (sum_congr rfl (fun P _ => eq P))

/-- The bound M here may grow with the physical ball and the size of
the lattice. Convergence and the bound are per owner. -/
structure Expansion (A : Finset ι) (f : ι → (ι → E) → R) : Prop where
  bounded : ∃ M : ℝ, ∀ L i X, ‖pieces D A L i X‖ ≤ M
  limit : ∀ i ∈ A, ∀ X, Tendsto (fun L => pieces D A L i X) atTop (𝓝 (f i X))

omit [CompleteSpace R] [NormedAlgebra ℝ R] [NormOneClass R] [DecidableEq κ] in
lemma partial_meas (A : Finset ι) (L : Finset κ) : Measurable (approx D A L) := by
  apply Finset.measurable_prod
  intro i _
  unfold pieces coord
  exact measurable_const.add (Finset.measurable_sum _ (fun k _ => D.meas k))

theorem identify [Countable κ] {f : ι → (ι → E) → R}
    (ind : Lists.Independent μ) (e0 : E) (small : ∀ L, D.Small μ L s)
    (event : Expansion D A f) :
    ListLimit.full D.S (D.amplitude μ) A = ∫ X, ∏ i ∈ A, f i X ∂μ := by
  have h : ListLimit.Admits D.S (D.w μ) (D.amplitude μ) (s^2) :=
    fun L => D.data μ ind e0 (small L)
  have t := ListLimit.list_limit h A
  simp_rw [← finite_integral D μ] at t
  refine tendsto_nhds_unique t (tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_)
  · exact Eventually.of_forall (fun L => (partial_meas D A L).aestronglyMeasurable)
  · obtain ⟨M,hM⟩ := event.bounded
    refine ⟨M^A.card, Eventually.of_forall (fun L => Eventually.of_forall ?_)⟩
    intro X
    unfold approx
    exact (Finset.norm_prod_le _ _).trans
      ((prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hM L i X)).trans_eq
        (prod_const M))
  · exact Eventually.of_forall (fun X =>
      tendsto_finsetProd A (fun i hi => event.limit i hi X))

theorem integral_log [Countable κ] {f g : ι → (ι → E) → R}
    (ind : Lists.Independent μ) (e0 : E) (small : ∀ L, D.Small μ L s)
    (hx : x ∈ A) (all : Expansion D A f) (del : Expansion D (A.erase x) g) :
    let I := ∫ X, ∏ i ∈ A, f i X ∂μ
    let J := ∫ X, ∏ i ∈ A.erase x, g i X ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ s^2 := by
  have h : ListLimit.Admits D.S (D.w μ) (D.amplitude μ) (s^2) :=
    fun L => D.data μ ind e0 (small L)
  have hj := (ListLimit.stable h (A.erase x)).1
  obtain ⟨hu,hs,hb⟩ := ListLimit.full_log h hx
  rw [← identify D μ ind e0 small all, ← identify D μ ind e0 small del]
  exact ⟨hu,hj,hs,hb⟩

end
end YMCS.OwnerLimit
