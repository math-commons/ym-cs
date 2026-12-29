import CellStokes

/-!
# Averaging the exact squares for the actual prediction paths
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}


variable {Y J : Type} [AddCommGroup Y] [Fintype J]

lemma without_detour (G : TreeQuotient.Grid X Y Axis J) (a : TreeQuotient.Field X Axis) :
    curl G.D (G.full a) = curl G.D (G.straight a) := by
  have e := G.detour a
  have t : G.full a + grad G.D (G.leg a) = G.straight a := by rw [e,sub_add_cancel]
  exact (TreeQuotient.gauge G.D (G.full a) (G.leg a)).symm.trans (congrArg (curl G.D) t)

lemma grid_formula (G : TreeQuotient.Grid X Y Axis J) (a : TreeQuotient.Field X Axis)
    (y : Y) (i j : Axis) :
    curl G.D (G.full a) y i j =
    ∑ r : J, G.w r * ∑ q ∈ range G.l, ∑ p ∈ range G.l,
      curl G.d a (G.corner y + offset G.d (G.walks r) + q • G.d j + p • G.d i) i j := by
  rw [without_detour]
  simp only [curl,Grid.straight,← sum_add_distrib,← sum_sub_distrib,
    G.aligned,run,← mul_add,← mul_sub]
  apply sum_congr rfl
  intro r _
  rw [add_right_comm (G.corner y) (G.l • G.d i),
      add_right_comm (G.corner y) (G.l • G.d j)]
  exact congrArg (G.w r * ·) (square G.d a _ i j G.l).symm

def location (y : Site M) (i j : Axis) (r : Seeds l) (q p : ℕ) :=
  start l y + offset (Prediction.d _) (walks l r) +
    q • Prediction.d _ j + p • Prediction.d _ i

theorem prediction (a : TreeQuotient.Field (Site (fine l M)) Axis) (y : Site M) (i j : Axis) :
    curl (Prediction.d M) ((grid l M).full a) y i j =
    (Fintype.card (Seeds l):ℂ)⁻¹ * ∑ r : Seeds l, ∑ q ∈ range l.val, ∑ p ∈ range l.val,
      curl (Prediction.d _) a (location y i j r q p) i j := by
  rw [mul_sum]
  exact grid_formula (grid l M) a y i j

#print axioms without_detour
#print axioms grid_formula
#print axioms prediction

end YMCS.Descent.Stokes
