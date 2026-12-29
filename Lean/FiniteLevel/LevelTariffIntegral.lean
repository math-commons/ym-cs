import LevelTariffDelete
/-!
# Variable allowance on the independent product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P Q : ℂ} {B C : ℝ}
theorem product {x : ℝ} (pos : 0 < x) (low : x ≤ 1/2) (ν : Measure E) [ν.IsAddHaarMeasure] (hr : 0 < r)
    (hd : Module.finrank ℝ E = 3) (small : ∀ i, row T i ≤ x/1048576) :
    ∃ D : (ι → E) → ℂ, (∀ X, (∀ i, ‖X i‖ ≤ r) → D X = ∑ a, T.f a X) ∧
      Within (2*x*Fintype.card ι) (∫ x, Complex.exp (D x) ∂Conditioned.product ν r) := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨(data T hr).sum univ,Weak.recover T hr,?_⟩
  have d := deletion T pos low ν hr hd small univ
  rw [card_univ] at d
  exact d

#print axioms product

end Tariff

end YMCS.Level.PureGuard
