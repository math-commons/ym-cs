import RealHistory
import PureGauge
import CornerInterval

namespace YMCS.ClassicalLift
open Ward Ward.Link Ward.Path Torus Torus.Cells AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section
variable {J : Type} {s C ρ ε : ℝ}

/-- One stage of the lift toward the finer grids. All stages are
series in the *same* variables, with the metric in final units. -/
structure Stage (J : Type) where
  M : Shape
  b : ℝ
  big : 1 ≤ b
  side : ∀ j, 1 ≤ (M j).val * b⁻¹
  p : J → Point M b⁻¹
  A : Axis → Links M (Series J)

variable (R : Stage J)

def localWeight (hs : 0 < s) (x : Site R.M) := w R.p hs.le {resize R.b⁻¹ (locate x)}
def potential (hs : 0 < s) (C : ℝ) :=
  ∀ a y j, cost (localWeight R hs y) (R.A a y j) ≤ min 1 (C*R.b⁻¹)
def ordinary (hs : 0 < s) (C : ℝ) :=
  ∀ a y j k, cost (localWeight R hs y) (curl (R.A a) y j k) ≤ C * R.b⁻¹ * R.b⁻¹

/-- A target increment has a single germ at the earlier stage.
Only its own old norm and the change of base are charged here. -/
def Defect (hs : 0 < s) (ρ ε b : ℝ) (W : Weight (J →₀ ℕ)) (E : Series J) :=
  ∃ (x : Site R.M) (F : Series (Letter R.M)) (L : ℝ),
    0 ≤ L ∧ (∀ G, cost W G ≤ L * cost (localWeight R hs x) G) ∧
    b^2 * L * cost (w (locate ∘ tail) hs.le {locate x}) F ≤ ε * R.b^2 ∧
    (∀ m, (slots m).card < 2 → entry m F = 0) ∧ OnVacuum F ρ ∧
    E = subst F (atSlot tail axis color R.A)

lemma scale_loss {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    (u*t^2) * (v * (t⁻¹)^3) = u*v*t⁻¹ := by field_simp

variable {R} {hs : 0 < s}
theorem cubic {b : ℝ} {W : Weight (J →₀ ℕ)} {E : Series J}
    (e : Defect R hs ρ ε b W E) (hc : 0 ≤ C) (hρ : ρ ≠ 0) (l : potential R hs C)
    (a : ordinary R hs C) :
    b^2 * cost W E ≤ ε * price s C * R.b⁻¹ := by
  obtain ⟨x,F,L,hL,m,old,low,vac,rfl⟩ := e
  have t : 0 < R.b := zero_lt_one.trans_le R.big
  let g : Column R.M → Series J := fun j => Path.gauge x j.1 (R.A j.2)
  have z := Link.thirdPower vac hρ low (atSlot tail axis color R.A) g
  have y := power tail axis color x R.A R.p F hs (inv_pos.mpr t) hc l a R.side
    (inv_le_one_of_one_le₀ R.big) z
  have p : 0 ≤ price s C := (by positivity : (0:ℝ) ≤ 48^4).trans (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left ((m _).trans (mul_le_mul_of_nonneg_left y hL))
    (sq_nonneg b)).trans ?_
  rw [← scale_loss t ε (price s C)]
  convert mul_le_mul_of_nonneg_right old
    (by positivity : 0 ≤ price s C * R.b⁻¹^3) using 1
  ring

end
end YMCS.ClassicalLift
