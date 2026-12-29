import ContinuingGerms
import AnalyticLinks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
variable {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    {p : E}


def coordinates (f : A →ₗ[ℝ] B) :=
  LinearMap.toMatrix (Module.finBasis ℝ A) (Module.finBasis ℝ B) f

def gramTest (f : A →ₗ[ℝ] B) : ℝ := ((coordinates f)ᵀ * coordinates f).det

theorem gram_zero (f : A →ₗ[ℝ] B) : gramTest f = 0 ↔ ∃ z, z ≠ 0 ∧ f z = 0 := by
  let a := Module.finBasis ℝ A
  let b := Module.finBasis ℝ B
  have e (x : A) :
      ((coordinates f)ᵀ * coordinates f) *ᵥ a.equivFun x = 0 ↔ f x = 0 := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_mul_self_mulVec_eq_zero,Module.Basis.equivFun_apply]
    change LinearMap.toMatrix a b f *ᵥ (a.repr x : _ → ℝ) = 0 ↔ _
    rw [LinearMap.toMatrix_mulVec_repr,← Module.Basis.equivFun_apply]
    exact map_eq_zero_iff _ b.equivFun.injective
  rw [gramTest,← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨x,rfl⟩ := a.equivFun.surjective v
    exact ⟨x,fun s => h (by rw [s,map_zero]),(e x).mp k⟩
  rintro ⟨z,h,k⟩
  exact ⟨a.equivFun z,fun s => h ((map_eq_zero_iff _ a.equivFun.injective).mp s),
    (e z).mpr k⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
