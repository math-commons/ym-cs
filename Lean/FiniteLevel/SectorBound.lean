import RayPartition
/-!
# A conditional Poincaré target with partial thermal coverage on the Wilson boxes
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

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

variable [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J]
variable {r : ℕ} {a v : ℝ}

open Kernel

def sectors (r : ℕ) (a v : ℝ) :=
  let μ := indexLaw n m j J
  let U := columns n m j h
  ∃ (ξ : Fin r → Measure (Links (spatial n m j) × J)) (_ : ∀ i, IsFiniteMeasure (ξ i))
    (w : Fin r → Links (spatial n m j) × J → ℝ),
      (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ ∧
      (∀ i, Continuous (w i)) ∧ (∀ i x, 0 < w i x) ∧
      a * U.mass μ ≤ ∑ i, U.portion μ (ξ i) ∧
      (∑ i, U.conditional μ (ξ i) (w i)) ≤
        (1-v) * ∑ i, (U.portion μ (ξ i))^2

theorem sectors_bound (p : 0 < a) (q : 0 < v) (w : sectors n m j h r a v) :
    pairBound l n m j (r/(v*a^2)) := by
  obtain ⟨ξ,t,g,d,c,o,u,y⟩ := w
  have k := (columns n m j h).covered ξ (columns_symm n m j h) d c o p.le q.le u y
  rw [Fintype.card_fin,columns_mass,columns_square] at k
  unfold pairBound
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact k

#print axioms sectors_bound

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
