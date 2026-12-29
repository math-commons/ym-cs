import WilsonSpaceBlendKernel
/-!
# Joint finite reflection positivity for all spatial weights
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time
variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
    {v : A → ℂ} {w : B → ℂ} {M : ℝ}


theorem stencil_positive {X : A × B → A × B → ℂ} (h : LinkRP.formPositive X)
    (f : A → B → ℂ) :
    LinkRP.formPositive (fun a b => stencil (f a) (f b) (fun i j => X (a,i) (b,j))) := by
  intro g
  have z := h (fun x => g x.1 * f x.1 x.2)
  simp only [Fintype.sum_prod_type,map_mul] at z
  apply le_trans z
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [stencil,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem centered_joint {N : Shape} {β : ℝ} {k : ℕ}
    (e : EvenBox N) (r : 1 ≤ β) (Y : A → Spatial N)
    (x : A → ℤ) (g : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (f : ∀ i, shapeMean β k (Y i).toContour ≠ 0) :
    LinkRP.formPositive (fun i j => across β k (Y i) (Y j) (x i+x j) - 1) := by
  rcases isEmpty_or_nonempty A with a|a
  · intro c
    simp
  obtain ⟨j,b⟩ := Countable.exists_injective_nat A
  let C := fun i => Y (Function.invFun j i)
  have n (i : A) : shapeMean β k (C (j i)).toContour ≠ 0 := by
    simpa only [C,Function.leftInverse_invFun b _] using f i
  have u := center (mixedVacuum e r C j x (d:=0) (Or.inl rfl) g n)
  simpa only [C,add_zero,Function.leftInverse_invFun b _] using u

#print axioms stencil_positive
#print axioms centered_joint
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
