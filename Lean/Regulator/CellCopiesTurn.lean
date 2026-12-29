import CellCopies
import CellTurn
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle

variable {n : ℕ}

variable {φ : ℂ → ℂ} {F : Mat I → Mat J}

lemma Amplifies.product (h : Amplifies φ F) (A : Fin (n+1) → Mat I) (t : Fin (n+1)) :
    partialProduct (fun t => F (A t)) t = F (partialProduct A t) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t q => rw [first,q,first,h.send]

lemma Amplifies.rotation {G : Type} [Group G] [TopologicalSpace G] {ρ : G → Mat I}
    (h : Amplifies φ F) (q : Rotation G I ρ) : Rotation _ _ (fun g => F (ρ g)) where
  smooth i j := (h.smooth.comp (continuous_matrix q.smooth)).matrix_elem i j
  cancel a b := by rw [← h.adj,← h.send,q.cancel]

lemma Rotation.inverse {G : Type} [Group G] [TopologicalSpace G] {ρ : G → Mat I}
    (q : Rotation G I ρ) (g : G) : (ρ g)ᴴ = ρ g⁻¹ := by
  have z (g : G) : (ρ 1)ᴴ * ρ g = ρ g := by simpa using q.cancel 1 g
  have w := congrArg conjTranspose (z g)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at w
  rw [← w,← q.cancel g g⁻¹,mul_inv_cancel]

variable {E : Type} [Fintype E]

omit [Fintype S] in
lemma temporal_reverse {ρ : (S → SU) → Mat J} (q : Rotation _ _ ρ) (s t : E → S)
    (β : ℝ) (n : ℕ) (y x : E → SU) (v : S → SU) :
    (temporal s t β n ρ y x v)ᴴ = temporal s t β n ρ x y v⁻¹ := by
  have m := bond_rotate s t β n v (rotate s t v⁻¹ x) y
  rw [← rotate_mul,mul_inv_cancel,show rotate s t 1 x = x by funext i; simp [rotate]] at m
  rw [bond_reverse β n y (rotate s t v⁻¹ x)] at m
  simp only [temporal,step,conjTranspose_smul,Complex.star_def,q.inverse,inv_inv,m]

end Bridge

end
end YMCS.Torus
