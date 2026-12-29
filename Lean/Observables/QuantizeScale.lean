import QuantizeTables

/-!
# One scale parameter for all three lengths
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

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

def rate {ι : Type} (x : ℝ) (P : ι → ι → ℂ) := fun i j => (x:ℂ)*P i j

lemma rate_limit {ι : Type} {P : ι → ι → ℂ} {Q : α → ι → ι → ℂ} {f : α → ℝ}
    (a : Tendsto f L (𝓝 x)) (p : ∀ i j, Tendsto (fun n => Q n i j) L (𝓝 (P i j))) (i j : ι) :
    Tendsto (fun n => rate (f n) (Q n) i j) L (𝓝 (rate x P i j)) :=
  ((Complex.continuous_ofReal.tendsto _).comp a).mul (p i j)

lemma gram_scale (z : ℝ) (A B : Mat I) :
    LengthChange.gram ((z:ℂ) • A) ((z:ℂ) • B) = ((z:ℂ)^2)*LengthChange.gram A B := by
  simp only [LengthChange.gram,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  ring

lemma scaled_sample (s : Sample o) (z : ℝ) :
    Fits o (rate (z^4) s.read.1) (rate (z^2) s.read.2.1) (rate (z^6) s.read.2.2) := by
  letI := s.finite
  let A := fun i => ((z^2:ℝ):ℂ) • s.front i
  let B := fun i => (z:ℂ) • s.back i
  have a : (B o)ᴴ = B o := by simp [B,s.blank]
  have b : A o = B o * B o := by
    simp only [A,B,s.power,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul,sq]
  have h : (rate (z^4) s.read.1,rate (z^2) s.read.2.1,rate (z^6) s.read.2.2) = tables A B := by
    refine Prod.ext (funext fun i => funext fun j => ?_)
      (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_))
    · simp only [rate,tables,A,Sample.read,gram_scale]
      push_cast
      ring
    · simp only [rate,tables,B,Sample.read,gram_scale,Complex.ofReal_pow]
    simp only [rate,tables,A,B,Sample.read,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← Complex.ofReal_mul,gram_scale]
    push_cast
    ring
  rw [Fits,h]
  exact fits A B a b

#print axioms rate_limit
#print axioms gram_scale
#print axioms scaled_sample

end YMCS.Marked.Quantize
