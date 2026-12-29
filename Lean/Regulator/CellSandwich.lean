import CellPure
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

lemma isolate_two (A D G : Mat J) (u v : ℝ)
    (t : ∀ i, A b i = if i = b then ↑u else 0)
    (g : ∀ i, G b i = if i = b then ↑v else 0) :
    (A * D * Gᴴ) b b = (↑u:ℂ) * ↑v * D b b := by
  simp only [mul_apply,conjTranspose_apply,t,g,Complex.star_def]
  simp [ite_mul,mul_ite,apply_ite conj]
  ring

lemma singlet_cross (y z x : Links N) :
    let R := pureGate q T
    (R.Q y)ᴴ * (T.Q x * (model p j h).M x * (T.Q x)ᴴ) * R.Q z =
    (R.Q y)ᴴ * (R.Q x * (model p j (trivial N)).M x * (R.Q x)ᴴ) * R.Q z := by
  intro R
  have t := isolate_two _ ((model p j h).M x) _ _ _ (row_mean q T y x) (row_mean q T z x)
  rw [compress_m p h q] at t
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] at t
  have u : (R.Q y)ᴴ * R.Q x = _ := pure_mean q T y x
  have v : (R.Q x)ᴴ * R.Q z = _ := pure_mean q T x z
  have f : folded β j x z = folded β j z x := by
    have t₀ := congrArg conjTranspose (pure_mean q T z x)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,pure_mean q T x z] at t₀
    simpa using congrArg (fun A => A () ()) t₀
  have d : (model p j (trivial N)).M x = (area β j x : ℂ) • (1 : Mat Unit) := rfl
  conv_rhs =>
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (R.Q y)ᴴ (R.Q x),u,v,d]
  ext i k
  change ((T.Q y)ᴴ * (T.Q x * (model p j h).M x * (T.Q x)ᴴ) * T.Q z) b b = _
  simp only [Matrix.mul_assoc,t]
  simp [f]
  ring

end Plane

end Bridge

end
end YMCS.Torus
