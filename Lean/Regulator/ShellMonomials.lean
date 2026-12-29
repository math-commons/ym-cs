import LayerLoss
import InnerDerivative
import PeriodDistance
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Degrees
open Real Metric YMCS.Ward.Path
variable {J : Type} {p : J → Site M × Axis} {u : J → ℝ} {L C G μ : ℝ}
variable {P : Series J} {m : J →₀ ℕ}

def diamAt (p : J → Site M × Axis) (x : Site M) (m : J →₀ ℕ) :=
  diam ({locate x} ∪ (fun i => locate (p i).1) '' (m.support : Set J))

def band (p : J → Site M × Axis) (x : Site M) (m : J →₀ ℕ) := ⌊diamAt p x m⌋₊

lemma band_inside {i : J} (a : i ∈ m.support) :
    inner x (band p x m+1) (p i).1 := by
  have k : dist (locate x) (locate (p i).1) ≤ diamAt p x m :=
    dist_le_diam_of_mem (Set.toFinite _).isBounded (Or.inl rfl) (Or.inr ⟨i,a,rfl⟩)
  intro j
  have u := (actualGrid M).2 x (p i).1 j
  rw [dist_comm] at k
  have b := u.trans_lt (k.trans_lt (Nat.lt_floor_add_one (diamAt p x m)))
  rw [YMCS.Ward.Path.offset,ZMod.valMinAbs_natAbs_eq_min] at b
  have v : min (((p i).1 j - x j).val) ((M j).val-((p i).1 j - x j).val) <
      band p x m + 1 := by unfold band; exact_mod_cast b
  omega

lemma quadratic (h : ∀ i, |u i| ≤ 1) (q : 2 ≤ deg m) (v : 0 ≤ L)
    (k : ∀ i ∈ m.support, |u i| ≤ L) :
    ‖YMCS.SeriesGradient.term P m u‖ ≤ ‖entry m P‖ * L^2 := by
  rw [YMCS.SeriesGradient.term,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have b : ∀ z ∈ slots m, ‖(u z.1:ℂ)‖ ≤ min L 1 := by
    intro z a
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_min (k _ (mem_sigma.mp a).1) (h _)
  have t : 0 ≤ min L 1 := le_min v zero_le_one
  refine (prod_le_prod (fun _ _ => norm_nonneg _) b).trans ?_
  rw [prod_const]
  exact (pow_le_pow_of_le_one t (min_le_right _ _) q).trans
    (pow_le_pow_left₀ t (min_le_left _ _) _)
end Fold

end
end YMCS.Torus.Vacuum.Forest
