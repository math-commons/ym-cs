import ProbeBound
/-!
# A strict pointwise wall comparison can be tested in any neighborhood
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

variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem local_probe {p q : X → ℝ} (cp : Continuous p) (cq : Continuous q) (a : ℝ)
    {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) (h : a * p x < q x) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧ f x = 1 ∧
      (∀ y, y ∉ s → f y = 0) ∧
      a * (∫ y, f y * p y ∂μ) < ∫ y, f y * q y ∂μ := by
  let u := s ∩ {y | a * p y < q y}
  have ou : IsOpen u := hs.inter (isOpen_lt (continuous_const.mul cp) cq)
  have xu : x ∈ u := ⟨hx,h⟩
  obtain ⟨f,zero,one,range⟩ := exists_continuous_zero_one_of_isClosed ou.isClosed_compl
    (isClosed_singleton (x:=x)) (Set.disjoint_singleton_right.mpr (not_not.mpr xu))
  have unit : f x = 1 := one (Set.mem_singleton x)
  refine ⟨f,f.continuous,range,unit,fun y hy => zero (fun t => hy t.1),?_⟩
  rw [← sub_pos,← integral_const_mul,← integral_sub
    (f:=fun y => f y * q y) (g:=fun y => a * (f y * p y))
    ((f.continuous.mul cq).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (f.continuous.mul cp)).integrable_of_hasCompactSupport
      (.of_compactSpace _))]
  have c : Continuous (fun y => f y * q y - a * (f y * p y)) :=
    (f.continuous.mul cq).sub (continuous_const.mul (f.continuous.mul cp))
  apply c.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=x) (.of_compactSpace _)
  · intro y
    change 0 ≤ f y * q y - a * (f y * p y)
    rw [mul_left_comm a,← mul_sub]
    by_cases hy : y ∈ u
    · exact mul_nonneg (range y).1 (sub_nonneg.mpr hy.2.le)
    rw [show f y = 0 from zero hy,zero_mul]
  rw [unit,one_mul,one_mul]
  exact (sub_pos.mpr h).ne'

#print axioms local_probe

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
