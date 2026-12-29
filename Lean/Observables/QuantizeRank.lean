import QuantizeRound

/-!
# A convergent squared norm of asymptotic projections has integral limit
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

lemma rank_bound (A : Mat I) (e : Aᴴ = A) :
    ∃ k : ℕ, |(k:ℝ) - ‖A‖^2| ≤ 6 * (‖A‖ * ‖A*A-A‖) := by
  have h : A.IsHermitian := e
  have q := rounded_sum h.eigenvalues
  have a := norm_diagonal h.eigenvectorUnitary h.eigenvalues
  have b := norm_diagonal h.eigenvectorUnitary (fun i => h.eigenvalues i*h.eigenvalues i-h.eigenvalues i)
  rw [← a,← b,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at q
  have c : A = Unitary.conjStarAlgAut ℂ (Mat I) h.eigenvectorUnitary
      (Matrix.diagonal (fun i => (h.eigenvalues i:ℂ))) := h.spectral_theorem
  rw [c]
  rw [← map_mul,← map_sub,diagonal_mul_diagonal,diagonal_sub]
  simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using q

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]
abbrev Chain (ι : ℕ → Type) := (n : ℕ) → Mat (ι n)

def Mass (A : Chain ι) (x : ℝ) := Tendsto (fun n => ‖A n‖^2) atTop (𝓝 x)
def Near (A B : Chain ι) := Tendsto (fun n => ‖A n - B n‖) atTop (𝓝 0)
variable {A B C D : Chain ι}

lemma Mass.length (h : Mass A x) : Tendsto (fun n => ‖A n‖) atTop (𝓝 (Real.sqrt x)) := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using (Filter.Tendsto.sqrt h)

theorem rank_limit (h : Mass A x) (e : ∀ n, (A n)ᴴ = A n) (v : Near (A*A) A) :
    ∃ k : ℕ, (k:ℝ) = x := by
  choose k b using fun n => rank_bound (A n) (e n)
  have g := (h.length.mul v).const_mul (6:ℝ)
  rw [mul_zero,mul_zero] at g
  have j : Tendsto (fun n => (k n:ℝ) - ‖A n‖^2) atTop (𝓝 0) := by
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact b n) g
  have u := j.add h
  simp only [sub_add_cancel,zero_add] at u
  exact Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto u
    (.of_forall fun n => ⟨k n,rfl⟩)

#print axioms rank_bound
#print axioms Mass.length
#print axioms rank_limit

end YMCS.Marked.Quantize
