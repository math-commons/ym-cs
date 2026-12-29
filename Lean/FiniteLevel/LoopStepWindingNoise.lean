import LoopStepWindingPull
/-!
# Exact coarse diagonal price of the mean-zero winding current
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Winding
variable {X : Type} [Fintype X] {n : ℕ} {w : Axis → ℤ}
    {L : Axis → X → ℝ}

lemma noise (p : 0 < n) (a : Fintype.card X = n^3)
    (e : ∀ i, ∑ x, L i x = n*(w i:ℝ)) :
    (∑ i, ∑ x, (L i x - (w i:ℝ)/n^2)^2) =
    (∑ i, ∑ x, L i x ^ 2) - (∑ i, (w i:ℝ)^2)/n := by
  rw [Finset.sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have g : (n:ℝ) ≠ 0 := by positivity
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,a,e,Nat.cast_pow]
  field_simp
  ring

theorem noise_price (p : 0 < n) (a : Fintype.card X = n^3)
    (e : ∀ i, ∑ x, L i x = n*(w i:ℝ)) (H : ℝ) :
    (∑ i, ∑ x, (L i x - (w i:ℝ)/n^2)^2)/H =
    (∑ i, ∑ x, L i x ^ 2)/H - (∑ i, (w i:ℝ)^2)/(n*H) := by
  rw [noise p a e,sub_div]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Winding

end Step

#print axioms Step.Winding.noise
#print axioms Step.Winding.noise_price

end YMCS.Torus.WilsonLoop.Time
