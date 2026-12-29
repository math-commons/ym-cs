import CloverShellBoxCount
/-! The optimized error price costs a cubic ratio of the integration radius to the averaging radius. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}
variable {c : Fin n → Site N} {r s : ℕ} {y : Site N} {b e : Axis → ℤ}

def geometricCost (n r : ℕ) (V M : ℝ) :=
  (M-1) * ((n:ℝ)^2 * (4*r+7)^3) / V

def nearCost (c : Fin n → Site N) (r s : ℕ) (β : ℝ) (k : ℤ) :=
  geometricCost n r ((2*(s:ℝ)+1)^3) (visibleCost (patchList (r+3+s) c) β k)

def globalCost (N : Shape) (n r : ℕ) (β : ℝ) (k : ℤ) :=
  geometricCost n r (Fintype.card (Site N)) (ratio N β k ^ 2)

lemma cost_count (c : Fin n → Site N) (r : ℕ) :
    ((collisions (patchList r c) (printSet c ∪ wings (patchList r c))).card:ℝ) ≤
      (n:ℝ)^2 * (4*r+7)^3 := by exact_mod_cast collision_cubic c r

theorem best_near (g : 0 ≤ β) (k : ℤ) (c : Fin n → Site N) (r : ℕ) (t : Tall (2*s+1) N) :
    best (patchList r c) (printSet c) β k ≤ nearCost c r s β k := by
  refine (best_observed (patch_nonempty s 0) _ _ β k).trans ?_
  rw [patch_size_exact t,nearCost,geometricCost]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (fee_visible g k (cover_list r c) s _) (cost_count c r)
    (Nat.cast_nonneg _) (sub_nonneg.mpr (visible_lower g k _))

theorem best_far (g : 0 ≤ β) (k : ℤ) (c : Fin n → Site N) (r : ℕ) :
    best (patchList r c) (printSet c) β k ≤ globalCost N n r β k := by
  refine (best_global g k _ _).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_count c r) (variance_price g k N)) (Nat.cast_nonneg _)

end YMCS.Marked.Shell
end
