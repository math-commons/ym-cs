import WSignedLevels
import WSignalUniform
/-! Deleting any set of spatial characters preserves time reflection positivity. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder
variable {β : ℝ} {a : ℕ} {A : Type} [Fintype A]

lemma gram_character (p : Priced N β k a θ) (x : A → ℤ)
    (s : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val) (χ : AddChar (Plane.Base N) ℂ) :
    LinkRP.formPositive (fun i j => coefficient (kernel N β k a (x i+x j)) χ) := by
  let F : Area → ℂ := fun y => χ (Function.invFun (chart N) y)
  have r : weights N F = frequency χ := by
    funext v
    rw [weights,frequency]
    simp only [F,Function.leftInverse_invFun (chart_inj N) _]
  have e (v : ℤ) : signal N β k a v F = coefficient (kernel N β k a v) χ := by
    rw [signal,r,← mode_diagonal]
    rfl
  simpa only [add_zero,e] using gram p x s (d:=0) (Or.inl rfl) F

lemma gram_sum {I : Type} (S : Finset I) (f : I → A → A → ℂ)
    (u : ∀ χ, LinkRP.formPositive (f χ)) :
    LinkRP.formPositive (fun i j => ∑ χ ∈ S, f χ i j) := by
  intro v
  simp only [mul_sum]
  have e (i : A) : (∑ j, ∑ χ ∈ S, v i * conj (v j) * f χ i j) =
      ∑ χ ∈ S, ∑ j, v i * conj (v j) * f χ i j := sum_comm
  simp only [e]
  rw [sum_comm]
  exact sum_nonneg (fun χ _ => u χ v)

theorem complement (p : Priced N β k a θ) (x : A → ℤ)
    (s : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (S : Finset Index) (d : Set.InjOn (character N) S) :
    LinkRP.formPositive (fun i j => kernel N β k a (x i+x j) 0 -
      ∑ m ∈ S, signal N β k a (x i+x j) (wave m)) := by
  let T := S.image (character N)
  have e (v : ℤ) : kernel N β k a v 0 - ∑ m ∈ S, signal N β k a v (wave m) =
      ∑ χ ∈ Tᶜ, coefficient (kernel N β k a v) χ := by
    have q := sum_add_sum_compl T (coefficient (kernel N β k a v))
    have b : (∑ χ, coefficient (kernel N β k a v) χ) = kernel N β k a v 0 := by
      simpa using reconstruct (kernel N β k a v) 0
    rw [b] at q
    rw [← q,add_comm,add_sub_assoc]
    simp only [T,sum_image d,self_response,sub_self,add_zero]
  simp only [e]
  exact gram_sum Tᶜ _ (gram_character p x s)

#print axioms complement
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
