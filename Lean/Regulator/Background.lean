import LocalRoot
import SpatialCost
import Evaluation

/-!
# From labelled occurrences to the actual background monomials

Each exponent label may involve many background Taylor variables.
They do not enter its independent support. Their total exponents add
when a sequence of labels contributes to the integrated logarithm.
-/

namespace YMCS.Background
open Occurrence AbsoluteSeries SpatialCost Evaluation Finset Activities
noncomputable section

variable {J α : Type*} (a : α → J →₀ ℕ)

def total (m : α →₀ ℕ) : J →₀ ℕ :=
  ∑ i ∈ m.support, m i • a i

theorem present (m : α →₀ ℕ) (j : J) (h : j ∈ (total a m).support) :
    ∃ i ∈ m.support, j ∈ (a i).support := by
  by_contra! no
  apply Finsupp.mem_support_iff.mp h
  rw [total,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i hi
  rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp (no i hi),smul_zero]

theorem product (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (m : α →₀ ℕ) :
    power u (total a m) = power (fun i => power u (a i)) m := by
  let v : Multiplicative (J →₀ ℕ) →* ℂ :=
    { toFun := fun z => power u z.toAdd
      map_one' := (character u hu).zero
      map_mul' := fun x y => (character u hu).prod x.toAdd y.toAdd }
  change v (Multiplicative.ofAdd (∑ i ∈ m.support, m i • a i)) = _
  simp only [ofAdd_sum, map_prod,ofAdd_nsmul,map_pow]
  rfl

theorem evaluate (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) (v : α → ℂ) (m : α →₀ ℕ) :
    power (fun i => power u (a i) * v i) m = power u (total a m) * power v m := by
  rw [product a u hu m]
  simp only [power,Finsupp.prod,mul_pow,prod_mul_distrib]

variable {ι Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    {s : J → Y} {L : α → Finset Y} (inc : ∀ i, ∀ j ∈ (a i).support, s j ∈ L i)
    (p : ι → Y) (x : ι)

include inc in
omit [PseudoMetricSpace Y] in
theorem subset (m : α →₀ ℕ) :
    positions p s x x (total a m) ⊆ (LocalRoot.points p L x m : Set Y) := by
  rintro z (rfl|rfl|⟨j,hj,rfl⟩)
  · exact mem_insert_self _ _
  · exact mem_insert_self _ _
  obtain ⟨i,hi,he⟩ := present a m j hj
  exact mem_insert_of_mem (term_sub L hi (inc i j he))

include inc in
theorem diameter (m : α →₀ ℕ) :
    Metric.diam (positions p s x x (total a m)) ≤ LocalRoot.spread p L x m := by
  refine Metric.diam_le_of_forall_dist_le (LocalRoot.positive x m) ?_
  intro y hy z hz
  apply le_sup' (fun k : Y × Y => dist k.1 k.2) (b := (y,z))
  exact mem_product.mpr ⟨subset a inc p x m hy,subset a inc p x m hz⟩

variable [Finite Y]
include inc in
theorem group {σ R : ℝ} (hs : 0 ≤ σ) (c : (α →₀ ℕ) → ℂ)
    (h : HasSum (fun m => ‖c m‖ * Real.exp (σ * LocalRoot.spread p L x m)) R) :
    ∃ z : A (J →₀ ℕ), cost ((actual p s hs).edge x x) z ≤ R ∧
      ∀ u : J → ℂ, ∀ hu : ∀ j, ‖u j‖ ≤ 1,
        HasSum (fun m => power u (total a m) * c m) (test (character u hu) z) := by
  let f := fun m => atom (total a m) (c m)
  have sz : Summable f := h.summable.of_norm_bounded (fun m => by
    rw [show f m = atom (total a m) (c m) from rfl,norm_atom]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hs (LocalRoot.positive x m))))
  refine ⟨_, sumLimit _ sz.hasSum h (fun m => by positivity) ?_, ?_⟩
  · intro m
    dsimp only [f]
    rw [atomCost,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (diameter a inc p x m) hs)) (norm_nonneg _)
  · intro u hu
    apply (sz.hasSum.map (test (character u hu)) (test _).continuous).congr_fun
    intro m
    exact (basis_eval (character u hu) (total a m) (c m)).symm

end
end YMCS.Background
