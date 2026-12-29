import WilsonSpaceHilbert
/-!
# Imaginary translation of analytically regularized states preserves the scalar product
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)


def move (t : ℝ) (x : Point) : Point :=
  (x.1,⟨x.2.val+t*Complex.I,by
    simpa [zone] using x.2.2⟩)

lemma move_zero (x : Point) : move 0 x = x := by simp [move]

lemma move_add (s t : ℝ) (x : Point) : move (s+t) x = move s (move t x) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  simp only [move,Complex.ofReal_add]
  ring

lemma pair_move (t : ℝ) (x y : Point) :
    pair W g c (move t x) (move t y) = pair W g c x y := by
  have e : (y.2.val+t*Complex.I) + conj (x.2.val+t*Complex.I) =
      y.2.val+conj x.2.val := by
    rw [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  simp only [pair,move,e]

include u in
theorem Represents.unitary [CompleteSpace E] (t : ℝ) :
    ∃ A : E →ₗᵢ[ℂ] E, ∀ x, A (φ x) = φ (move t x) := by
  refine Time.Mixed.embed (w:=φ ∘ move t) u.total ?_
  intro x y
  exact (u.inner _ _).trans ((pair_move _ _ _).trans (u.inner _ _).symm)

#print axioms move
#print axioms move_zero
#print axioms move_add
#print axioms pair_move
#print axioms Represents.unitary
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
