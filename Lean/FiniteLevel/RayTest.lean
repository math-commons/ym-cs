import RayFloor
/-!
# An exact strict comparison by continuous positive weights, including zero columns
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

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

namespace Kernel
variable (K : Kernel X Unit)

open Variance
variable {B : ℝ}

theorem floor_bound (s : K.adj = K) {ε : ℝ} (e : 0 < ε) :
    K.variation μ (fun x => K.diagonal μ x + ε) ≤
      (K.mass μ)^2 - (K.square μ).mass μ + μ.real Set.univ * ε * K.mass μ := by
  have c : Continuous (fun x => K.diagonal μ x + ε) := K.diag_cont.add continuous_const
  have p : ∀ x, 0 < K.diagonal μ x + ε := fun x => add_pos_of_nonneg_of_pos (K.diag_nn x) e
  rw [← K.variation_eq s c p]
  linarith only [show radial μ (fun x => K.diagonal μ x + ε) (K.diagonal μ) ≤
    μ.real Set.univ * ε * K.mass μ from radial_floor K.diag_cont K.diag_nn e]

theorem choose_floor (s : K.adj = K) (a : (K.mass μ)^2 - (K.square μ).mass μ < B) :
    ∃ ε : ℝ, 0 < ε ∧ K.variation μ (fun x => K.diagonal μ x + ε) < B := by
  let D := B - ((K.mass μ)^2 - (K.square μ).mass μ)
  have d : 0 < D := sub_pos.mpr a
  let N := μ.real Set.univ * K.mass μ
  have c : 0 < |N|+1 := by positivity
  let ε := D / (|N|+1)
  have e : 0 < ε := div_pos d c
  refine ⟨ε,e,(K.floor_bound s e).trans_lt ?_⟩
  have q : N * ε < D := by
    apply (mul_lt_mul_of_pos_right ((le_abs_self N).trans_lt (lt_add_one _)) e).trans_eq
    exact mul_div_cancel₀ D c.ne'
  dsimp only [N,D] at q
  linarith only [q]

def concentrated (μ : Measure X) (B : ℝ) :=
  ∃ w : X → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ K.variation μ w < B

theorem concentrated_iff (s : K.adj = K) :
    K.concentrated μ B ↔ (K.mass μ)^2 - (K.square μ).mass μ < B := by
  constructor
  · rintro ⟨w,c,p,h⟩
    exact (K.variation_bound s c p).trans_lt h
  intro a
  obtain ⟨ε,e,v⟩ := K.choose_floor s a
  exact ⟨_,K.diag_cont.add continuous_const,fun x => add_pos_of_nonneg_of_pos (K.diag_nn x) e,v⟩

end Kernel

#print axioms Kernel.floor_bound
#print axioms Kernel.choose_floor
#print axioms Kernel.concentrated_iff

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
