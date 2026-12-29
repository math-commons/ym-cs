import WallRotate
/-!
# Local plaquette factors for a wall and a reflected temporal bond
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} {n : ℕ}

def price (β r : ℝ) (g : SU) :=
  SiteCut.boltzmann β (defect g) * (1 - SiteCut.ramp r (defect g))

lemma price_cont (β r : ℝ) : Continuous (price β r) := by
  have c : Continuous (SiteCut.ramp r) := by unfold SiteCut.ramp; fun_prop
  exact ((SiteCut.bcont β).comp defect_continuous).mul (continuous_const.sub (c.comp defect_continuous))

lemma price_nn (β r : ℝ) (g : SU) : 0 ≤ price β r g :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))

lemma price_inv (β r : ℝ) (g : SU) : price β r g⁻¹ = price β r g := by
  simp only [price,inverse_charge]

lemma price_flip (β r : ℝ) (a b x y : SU) :
    price β r (a * y * b⁻¹ * x⁻¹) = price β r (a⁻¹ * x * b * y⁻¹) := by
  rw [← price_inv β r (a * y * b⁻¹ * x⁻¹)]
  have e : a⁻¹ * x * b * y⁻¹ = LocalDet.spinUp a⁻¹ (a * y * b⁻¹ * x⁻¹)⁻¹ := by
    unfold LocalDet.spinUp
    group
  rw [e]
  simp only [price,LocalDet.spin_defect]

def onSlice (β r : ℝ) (X : Links N) :=
  ∏ x : Base N, price β r (X (x,0) * X (δ 0 x,1) * (X (δ 1 x,0))⁻¹ * (X (x,1))⁻¹)

def across (β r : ℝ) (Y X : Links N) (v : Line N) :=
  ∏ e : Plane.Edge N, price β r (v e.1 * Y e * (v (δ e.2 e.1))⁻¹ * (X e)⁻¹)

lemma onSlice_nn (β r : ℝ) (X : Links N) : 0 ≤ onSlice β r X :=
  prod_nonneg (fun _ _ => price_nn _ _ _)

lemma onSlice_cont (β r : ℝ) : Continuous (onSlice (N:=N) β r) := by
  apply continuous_finsetProd
  intro x _
  apply (price_cont _ _).comp
  fun_prop

lemma across_cont (β r : ℝ) :
    Continuous (fun a : Links N × Links N × Line N => across β r a.1 a.2.1 a.2.2) := by
  apply continuous_finsetProd
  intro e _
  apply (price_cont _ _).comp
  fun_prop

theorem across_reverse (β r : ℝ) (Y X : Links N) (v : Line N) :
    across β r Y X v = across β r X Y v⁻¹ :=
  by
    unfold across
    apply prod_congr rfl
    intro e _
    simp only [Pi.inv_apply,inv_inv]
    exact price_flip _ _ _ _ _ _

#print axioms price_cont
#print axioms price_nn
#print axioms price_inv
#print axioms price_flip
#print axioms onSlice_nn
#print axioms onSlice_cont
#print axioms across_cont
#print axioms across_reverse

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
