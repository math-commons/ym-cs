import SpatialCost
import Evaluation

/-!
# Identifying Taylor variables under projection

The map need not be injective. It acts on the completed coefficient
algebra and can be applied before or after multiplying the kernels.
-/

namespace YMCS.ProjectSeries
open AbsoluteSeries SpatialCost UniformSpace Finset
noncomputable section

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (τ : M →+ N)

theorem finite_continuous : Continuous (AddMonoidAlgebra.mapDomainRingHom ℂ τ) := by
  refine (AddMonoidHomClass.lipschitz_of_bound _ 1 ?_).continuous
  intro x
  conv_lhs => rw [← expand x,map_sum]
  rw [one_mul,size x]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
    rw [AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single,basis])

def fold : A M →+* A N :=
  Completion.mapRingHom (AddMonoidAlgebra.mapDomainRingHom ℂ τ) (finite_continuous τ)

theorem continuous_fold : Continuous (fold τ) := Completion.continuous_map

theorem basis_fold (m : M) (z : ℂ) : fold τ (atom m z) = atom (τ m) z := by
  rw [atom,atom,fold,Completion.mapRingHom_coe,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]

theorem shrink (v : Weight N) (w : Weight M) {B : ℝ} (nn : 0 ≤ B)
    (h : ∀ m, v.val (τ m) ≤ B * w.val m) (x : A M) :
    cost v (fold τ x) ≤ B * cost w x := by
  refine sumLimit v ((reconstruct x).map (fold τ) (continuous_fold τ))
    ((converges w x).hasSum.mul_left B)
    (fun m => mul_nonneg nn (mul_nonneg (pos _ _) (norm_nonneg _))) ?_
  intro m
  change cost v (fold τ (atom m (entry m x))) ≤ B * (w.val m * ‖entry m x‖)
  rw [basis_fold,atomCost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (norm_nonneg _)

open Evaluation

theorem repeated (u : Value M) (v : Value N) (eq : ∀ m, u.atM m = v.atM (τ m)) (x : A M) :
    test v (fold τ x) = test u x := by
  have h := ((reconstruct x).map (fold τ) (continuous_fold τ)).map (test v) (test v).continuous
  have g := (reconstruct x).map (test u) (test u).continuous
  exact h.unique (g.congr_fun fun m => by simp [basis_fold,basis_eval,eq])

variable {I J I' J' Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (p : I → Y) (s : J → Y) (t : I' → Z) (u : J' → Z)
    (f : Y → Z) (g : I → I') (h : J → J')
    (base : ∀ i, t (g i) = f (p i)) (slot : ∀ j, u (h j) = f (s j))

omit [PseudoMetricSpace Y] [PseudoMetricSpace Z] in
include base slot in
theorem support (x y : I) (m : J →₀ ℕ) :
    positions t u (g x) (g x) (Finsupp.mapDomain h m) ⊆ f '' positions p s x y m := by
  classical
  rintro z (rfl|rfl|⟨j,hj,rfl⟩)
  · exact ⟨p x,Or.inl rfl,(base x).symm⟩
  · exact ⟨p x,Or.inl rfl,(base x).symm⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hj)
    exact ⟨s a,Or.inr (Or.inr ⟨a,ha,rfl⟩),(slot a).symm⟩

variable [Finite Y] [Finite Z]
include base slot in
theorem spare {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (lip : LipschitzWith 1 f)
    (x y : I) (a : A (J →₀ ℕ)) :
    cost ((actual t u hr).edge (g x) (g x)) (fold (Finsupp.mapDomain.addMonoidHom h) a) ≤
    Real.exp (-c * dist (p x) (p y)) * cost ((actual p s (add_nonneg hr hc)).edge x y) a := by
  apply shrink _ _ _ (Real.exp_pos _).le
  intro m
  have h1 := Metric.diam_mono (support p s t u f g h base slot x y m)
    (Set.toFinite _).isBounded
  have h2 := lip.diam_image_le (positions p s x y m) (Set.toFinite _).isBounded
  simp only [NNReal.coe_one,one_mul] at h2
  have h3 : dist (p x) (p y) ≤ Metric.diam (positions p s x y m) :=
    Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (Or.inl rfl) (Or.inr (Or.inl rfl))
  simp only [actual,← Real.exp_add,Real.exp_le_exp]
  change r * Metric.diam (positions t u (g x) (g x) (Finsupp.mapDomain h m)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) hr,mul_le_mul_of_nonneg_left h3 hc]

end
end YMCS.ProjectSeries
