import ShiftedFields
/-!
# Covariance of both gauge factors and every amplified spin layer
The proof uses the very same temporal link change for all powers of
the unpaired determinant.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
open Transport
variable {d : Steps S} {p : Equiv.Perm S}

omit [DecidableEq S] in
lemma Admits.area (h : Admits d p) (β : ℝ) (j : ℕ) (X : Links S) :
    Board.area d β j (pull p X) = Board.area d β j X := by
  unfold Board.area
  rw [← Equiv.prod_comp p (fun x => plaquette β j (pla d X x))]
  refine prod_congr rfl fun x _ => ?_
  change plaquette _ _ (X (p x,0) * X (p (d 0 x),1) *
    (X (p (d 1 x),0))⁻¹ * (X (p x,1))⁻¹) = _
  rw [h,h]
  rfl

omit [DecidableEq S] in
lemma Admits.tile (h : Admits d p) (β : ℝ) (j : ℕ) (Y X : Links S) (v : Line S) :
    Board.tile d β j (pull p Y) (pull p X) (line p v) = Board.tile d β j Y X v := by
  unfold Board.tile bond
  rw [← Equiv.prod_comp (edges p) (fun i =>
    (plaquette β j (rotate src (dst d) v⁻¹ X i * (Y i)⁻¹) : ℂ))]
  apply prod_congr rfl
  rintro ⟨x,i⟩ _
  change (plaquette β j ((v (p x))⁻¹ * X (p x,i) * ((v (p (d i x)))⁻¹)⁻¹ *
    (Y (p x,i))⁻¹):ℂ) = _
  rw [h]
  rfl

variable {β : ℝ} {φ : ℂ → ℂ} {F : AllMat (Row S) → Mat J}

lemma Admits.layer (h : Admits d p) (b : 0 ≤ β) (j : ℕ)
    (f : Amplifies φ F) (X : Links S) :
    (model d b j f).M (pull p X) * F (turn (perm p)ᴴ) =
      F (turn (perm p)ᴴ) * (model d b j f).M X := by
  simp only [model,h.area,Matrix.smul_mul,Matrix.mul_smul,← f.send,h.spin]

lemma Admits.bond (h : Admits d p) (b : 0 ≤ β) (j : ℕ)
    (f : Amplifies φ F) (Y X : Links S) (v : Line S) :
    (model d b j f).P (pull p Y) (pull p X) (line p v) * F (turn (perm p)ᴴ) =
      F (turn (perm p)ᴴ) * (model d b j f).P Y X v := by
  have e : ∀ (Y X : Links S) (v : Line S), (model d b j f).P Y X v =
      Board.tile d β j Y X v • F (turn (colour v)) := by
    intro Y X v
    simp only [model,temporal,Torus.Bridge.step,inv_inv]
    rfl
  rw [e,e,h.tile,Matrix.smul_mul,Matrix.mul_smul,← f.send,← f.send,colour_rotate]

end Board

#print axioms Board.Admits.area
#print axioms Board.Admits.tile
#print axioms Board.Admits.layer
#print axioms Board.Admits.bond

end FiveBox
end YMCS.Marked.FiniteLevel
