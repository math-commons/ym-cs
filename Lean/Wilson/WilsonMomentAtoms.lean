import WilsonMomentPowers
/-!
# Exact positive atomic quadrature on every padded time mesh
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}

structure Atoms (n : ℕ) where
  base : Fin (n+2) → ℝ
  mass : Fin (n+2) → ℝ
  live : ∀ i, 0 ≤ base i
  pos : ∀ i, 0 ≤ mass i

def Atoms.value (D : Atoms n) (m : ℕ) := ∑ i, D.mass i * D.base i ^ m

lemma diagonal_eval [DecidableEq J] (A : Matrix J (Fin (n+1)) ℂ) (w : J → ℝ) (m : ℕ) :
    (Aᴴ * (Matrix.diagonal fun i => (w i:ℂ))^m * A) 0 0 =
      (↑(∑ i, ‖A i 0‖^2 * w i^m) : ℂ) := by
  rw [Matrix.diagonal_pow,Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def,Pi.pow_apply,
    Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',Complex.ofReal_pow]
  ring

theorem Good.atomic (p : Good F n) :
    ∃ D : Atoms n, ∀ m : ℕ, m ≤ 2*n → D.value m = F m := by
  obtain ⟨T,A,c⟩ := p.chain
  let U := c.pos.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Mat (Fin (n+2))) U
  let w := c.pos.isHermitian.eigenvalues
  let D := Matrix.diagonal (fun i => (w i:ℂ))
  let V := U.valᴴ*A
  have g : T = e D := c.pos.isHermitian.spectral_theorem
  refine ⟨⟨w,fun i => ‖V i 0‖ ^ 2,c.pos.eigenvalues_nonneg,fun _ => sq_nonneg _⟩,?_⟩
  intro m h
  apply Complex.ofReal_injective
  change (↑(∑ i, ‖V i 0‖^2 * w i^m) : ℂ) = _
  rw [← c.power m h,← diagonal_eval]
  have eq : T^m = e (D^m) := by rw [g,map_pow]
  rw [eq]
  unfold e
  rw [Unitary.conjStarAlgAut_apply]
  unfold D V
  rw [conjTranspose_mul,conjTranspose_conjTranspose,star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

#print axioms Atoms
#print axioms Atoms.value
#print axioms diagonal_eval
#print axioms Good.atomic
end YMCS.Torus.WilsonLoop.Profile.Quadrature
