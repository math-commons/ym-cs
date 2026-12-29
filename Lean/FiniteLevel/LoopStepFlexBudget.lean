import LoopStepFlexWord
/-!
# Arbitrary finite marked budget with an unchanged unmarked clipping radius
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

namespace Flex
variable {δ C A r : ℝ}

structure Tune (δ C A r : ℝ) (D : ℕ) where
  ε : ℝ
  η : ℝ
  ep : 0 < ε
  hp : 0 < η
  cap : η ≤ ε * δ
  reserve : η/δ ≤ Flex.reserve D
  charge : (C+ε*A)*δ/r ≤ 1/4

def tune (p : 0 < δ) (b : 0 < r) (u : 1 ≤ C) (v : 0 ≤ A)
    (s : C*δ/r ≤ 1/8) (D : ℕ) : Tune δ C A r D := by
  let ε := (1+A)⁻¹
  have e : 0 < ε := by unfold ε; positivity
  let η := min ε (reserve D)*δ
  have h : 0 < η := mul_pos (lt_min e (reserve_pos _)) p
  refine ⟨ε,η,e,h,mul_le_mul_of_nonneg_right (min_le_left ..) p.le,
    (div_le_iff₀ p).mpr (mul_le_mul_of_nonneg_right (min_le_right ..) p.le),?_⟩
  have k : ε*A ≤ 1 := by
    rw [show ε*A = A/(1+A) by unfold ε; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have g : C+ε*A ≤ C+C := by linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g p.le) b.le).trans ?_
  rw [add_mul,add_div]
  linarith

theorem arbitrary (p : 0 < δ) (b : 0 < r) (u : 1 ≤ C) (v : 0 ≤ A)
    (s : C*δ/r ≤ 1/8) (D : ℕ) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ η ≤ ε*δ ∧ (C+ε*A)*δ/r ≤ 1/4 ∧
      ∀ (t : ℝ) (n : ℕ) (a : Fin n → Occ t η δ ε) (X : ℝ), 1 ≤ X →
        (∀ i, (a i).M ≤ X) → (∑ i, (a i).j) ≤ D →
        ∏ i, (a i).left ≤ (∏ i, (a i).cost)*Real.exp (X^2/8) := by
  let k := tune p b u v s D
  refine ⟨k.ε,k.η,k.ep,k.hp,k.cap,k.charge,?_⟩
  intro t n a X px h q
  exact high univ a k.reserve (div_nonneg k.hp.le p.le) px (fun i _ => h i) q

end Flex
end Step

#print axioms Step.Flex.tune
#print axioms Step.Flex.arbitrary

end YMCS.Torus.WilsonLoop.Time
