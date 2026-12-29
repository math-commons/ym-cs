import PulseFaces
/-!
# Products of local face contractions remain admissible, even at repeated faces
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Vacuum.Forest
variable {β c D t : ℝ} {k : ℤ} {f g : Field N → ℂ}

def Factor (f : Field N → ℂ) := ∃ F : Facet.Tests N, F.full = f

lemma Factor.mul (a : Factor f) (b : Factor g) : Factor (fun U => f U * g U) := by
  obtain ⟨F,rfl⟩ := a
  obtain ⟨G,rfl⟩ := b
  refine ⟨⟨fun i U => F.fn i U * G.fn i U,fun i => (F.cont i).mul (G.cont i),
    fun i U => ?_,fun i U V w => ?_⟩,?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ (F.bound _ _) (norm_nonneg _) (G.bound _ _)
  · rw [F.depends i U V w,G.depends i U V w]
  · funext U
    simp only [Facet.Tests.full,prod_mul_distrib]

lemma Factor.basic (i : Place N) (a : Continuous f) (p : ∀ U, ‖f U‖ ≤ 1)
    (b : ∀ U V, Facet.agree i U V → f U = f V) : Factor f := by
  refine ⟨⟨fun j U => if j = i then f U else 1, fun j => ?_,fun j U => ?_,
    fun j U V w => ?_⟩,?_⟩
  · by_cases h : j = i <;> simp only [h,if_true,if_false]
    · exact a
    · exact continuous_const
  · split
    · exact p _
    · simp
  · by_cases h : j = i
    · subst j
      simp [b U V w]
    · simp [h]
  · funext U
    simp [Facet.Tests.full]

lemma Factor.unit (N : Shape) : Factor (fun _ : Field N => 1) :=
  ⟨⟨fun _ _ => 1,fun _ => continuous_const,fun _ _ => by simp,fun _ _ _ _ => rfl⟩,by
    funext U; simp [Facet.Tests.full]⟩

lemma Factor.cont (a : Factor f) : Continuous f := by
  obtain ⟨F,rfl⟩ := a
  exact continuous_finsetProd _ (fun i _ => F.cont i)

#print axioms Factor.mul
#print axioms Factor.basic
#print axioms Factor.unit
#print axioms Factor.cont

end Pulse
end YMCS.Torus.WilsonLoop.Time
