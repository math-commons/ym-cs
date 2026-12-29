import CellBand
import CellSeal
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
open scoped Kronecker

namespace Plane
open Vacuum.Forest.Coupling
variable {N : Shape} {n j r : ℕ} {β : ℝ} {F : AllMat (Row N) → Mat J}

open Strip
variable [DecidableEq J] {b : J} {p : 0 ≤ β}
    {h : Amplifies (fun z => z^r) F} (q : Keeps (filled _) b F)
    (T : Gate (model p j h) I)

include q in
lemma row_mean (y x : Links N) (i : J) :
    ((T.Q y)ᴴ * T.Q x) b i = if i = b then (folded β j y x : ℂ) else 0 := by
  rw [T.eqn]
  simp_rw [compress_p p h q,tile_real]
  split <;> simp [*,folded,integral_complex_ofReal]

include q in
lemma gram_bound (y : Links N) : (((T.Q y)ᴴ * T.Q y) b b).re ≤ 1 := by
  rw [row_mean q T,if_pos rfl,Complex.ofReal_re]
  exact (folded_bounds p j y y).2

lemma isolate (A D : Mat J) (u : ℝ) (t : ∀ i, A b i = if i = b then ↑u else 0) :
    (A * D * Aᴴ) b b = (↑u:ℂ)^2 * D b b := by
  simp only [mul_apply,conjTranspose_apply,t,Complex.star_def]
  simp [ite_mul,mul_ite,apply_ite conj]
  ring

include q in
lemma ray (y x : Links N) :
    ((T.Q y)ᴴ * (T.Q x * (model p j h).M x * (T.Q x)ᴴ) * T.Q y) b b =
      ((folded β j y x)^2 * area β j x : ℝ) := by
  have u := isolate _ ((model p j h).M x) _ (row_mean q T y x)
  rw [compress_m p h q] at u
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at u
  simpa only [Matrix.mul_assoc,Complex.ofReal_mul,Complex.ofReal_pow] using u

end Plane

end Bridge

end
end YMCS.Torus
