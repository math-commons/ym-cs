import PeriodicParent
import AnchorBudget
import CutoffUniform

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

def cellOf (x : Free l M) := parent l M x.val.1

theorem cell_size (y : Site M) :
    (univ.filter (fun x : Free l M => cellOf x = y)).card ≤ 3*l.val^3 := by
  let U := univ.filter (fun x => parent l M x = y)
  have h : (univ.filter (fun x : Free l M => cellOf x = y)).card ≤
      (U ×ˢ (univ : Finset Axis)).card :=
    card_le_card_of_injOn Subtype.val (fun x hx =>
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,mem_univ _⟩)
      Subtype.val_injective.injOn
  rw [card_product,card_univ,show Fintype.card Axis = 3 by simp [Axis],mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left _ (Ward.Path.cube l y))

def packCut (l : ℕ+) (u : ℝ) := u / (1 + 3*(l.val:ℝ)^3)

lemma pack_pos (l : ℕ+) {u : ℝ} (p : 0 < u) : 0 < packCut l u := by
  unfold packCut
  positivity

lemma pack {t u : ℝ} (a : 0 < t) (p : 0 < u) (b : t ≤ packCut l u) (y : Site M) :
    ((univ.filter (fun x : Free l M => cellOf x = y)).card:ℝ) * (t/u)^2 ≤ 1 := by
  let F : ℝ := 3*(l.val:ℝ)^3
  have n : 0 ≤ F := by unfold F; positivity
  have h : ((univ.filter (fun x : Free l M => cellOf x = y)).card:ℝ) ≤ F := by
    unfold F
    exact_mod_cast cell_size (l := l) y
  have g : t * (1 + F) ≤ u := (le_div_iff₀ (by positivity : 0 < 1+F)).mp b
  have r : t ≤ u := (le_mul_of_one_le_right a.le (le_add_of_nonneg_right n)).trans g
  refine (mul_le_mul h (pow_le_of_le_one (by positivity) ((div_le_one p).mpr r)
    (show (2:ℕ) ≠ 0 by decide)) (sq_nonneg _) n).trans ?_
  rw [← mul_div_assoc,div_le_one p]
  linarith

end
end YMCS.Torus.Vacuum.Slice.TwoFields
