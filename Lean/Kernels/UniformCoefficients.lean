import UniformPartition
import CoreRecipe

/-! Scalar-free sufficient conditions for the unmarked torus limit. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid

theorem coefficient_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (x : Recipe l τ k) (y : Recipe m τ k),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      (x.coefficients → y.coefficients → PartitionLimit k) := by
  obtain ⟨l,m,x,y,o,j,s,t,c,g⟩ := unmarked_reduction ht k
  exact ⟨l,m,x,y,o,j,s,t,c,fun a b =>
    g (x.of_coefficients (by omega) a) (y.of_coefficients (by omega) b)⟩

end YMCS.Descent
