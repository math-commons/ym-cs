import WilsonArrayReal
/-!
# Complex linear relations pass from time profiles to arbitrary energy windows
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}
open ProbabilityTheory
variable {ε : ℝ}
variable {H : ℝ → ℝ} {z : ℂ}

variable {E : ∀ n, Atoms n} {α β : FiniteMeasure Band}

variable {ρ σ : FiniteMeasure ℝ}

variable {U : I → ℝ → ℝ} {R : I → FiniteMeasure ℝ}


theorem vanish_complex (p : ∀ i, Laplace (R i) (U i)) (x : I → ℂ)
    (e : ∀ t ∈ interval, ∑ i, x i * (U i t:ℂ) = 0) (B : Set ℝ) :
    ∑ i, x i * (amount (R i) B:ℂ) = 0 := by
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.zero_re] using
      vanish_real p (fun i => (x i).re) (fun t h => by
        simpa using congrArg Complex.re (e t h)) B
  simpa using vanish_real p (fun i => (x i).im) (fun t h => by
    simpa using congrArg Complex.im (e t h)) B

theorem transfer (p : ∀ i, Laplace (R i) (U i)) (d : Laplace ρ G) (x : I → ℂ)
    (e : ∀ t ∈ interval, ∑ i, x i * (U i t:ℂ) = G t) (B : Set ℝ) :
    ∑ i, x i * (amount (R i) B:ℂ) = amount ρ B := by
  let r : Option I → FiniteMeasure ℝ := fun i => i.elim ρ R
  let w : Option I → ℝ → ℝ := fun i => i.elim G U
  let c : Option I → ℂ := fun i => i.elim (-1) x
  have h (i : Option I) : Laplace (r i) (w i) :=
    by cases i with | none => exact d | some i => exact p i
  have a (t : ℝ) (u : t ∈ interval) : ∑ i, c i * (w i t:ℂ) = 0 := by
    simp only [Fintype.sum_option,w,c,Option.elim_none,Option.elim_some,e t u,neg_one_mul,
      neg_add_cancel]
  have z := vanish_complex h c a B
  simp only [Fintype.sum_option,r,c,Option.elim_none,Option.elim_some,neg_one_mul] at z
  exact neg_add_eq_zero.mp z |>.symm

#print axioms vanish_complex
#print axioms transfer
end YMCS.Torus.WilsonLoop.Profile.Quadrature
