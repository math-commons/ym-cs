import CloverSchwarz
/-! Uniform control of mixed separated words by their two reflected squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Half Reversal Bridge.Plane
open scoped ComplexConjugate ComplexOrder
namespace LinkRP
variable {r : ℕ}

variable {ι J : Type} [Fintype ι] [Fintype J]

def boundedBySquares {d : ι → ℕ} (p : ∀ i, Fin (d i) → Label) (M : ι → ι → ℂ) :=
  ∀ i j, ‖M i j‖ ^ 2 ≤ (signs (p i) * M i i).re * (signs (p j) * M j j).re

lemma sign_norm (p : Fin n → Label) : ‖signs p‖ = 1 := by
  rw [signs,norm_prod]
  refine prod_eq_one (fun i _ => ?_)
  unfold parity
  split <;> simp

lemma bound_form {d : ι → ℕ} {p : ∀ i, Fin (d i) → Label} {M : ι → ι → ℂ}
    (h : ∀ c, 0 ≤ ∑ i, ∑ j, weight c p i j * M i j) :
    boundedBySquares p M := by
  have v : formPositive (fun i j => signs (p j) * M i j) := by
    intro c
    simpa only [weight,mul_assoc] using h c
  intro i j
  simpa only [norm_mul,sign_norm,one_mul] using schwarz v i j

omit [Fintype J] in
theorem mesh_bound (hg : 0 < g) (k : ℤ) (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label)
    (f : ∀ i, Fin (d i) → J) (w : Window R J) :
    boundedBySquares p (fun i j =>
      reading g k (Fin.append (p i) (p j)) (observe (f i) (f j) w)) :=
  bound_form (fun c => gram hg k d p f c w)

theorem continuum_bound {F : ∀ n : ℕ, (Fin n → Label) → Samples n → ℂ} (h : OS F)
    {L : Period} {X : J → Axis → ℝ} (hL : L ∈ sizes) (hx : inHalf X)
    (d : ι → ℕ) (p : ∀ i, Fin (d i) → Label) (f : ∀ i, Fin (d i) → J)
    (hf : ∀ i, (L,X ∘ f i) ∈ separated (d i)) :
    boundedBySquares p (fun i j =>
      F (d i+d j) (Fin.append (p i) (p j)) (joined L X (f i) (f j))) :=
  bound_form (h hL hx d p f hf)

end LinkRP

end YMCS.Marked
end
