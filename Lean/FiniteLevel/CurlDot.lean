import CurlNoise
/-!
# Real Hilbert products of color-labelled link vectors recover the lattice covariance
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

lemma sum_grid (f : ℕ → ℕ → ℕ → ℂ) (N : ℕ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, f i j k) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f i j k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N, ∑ k : Fin N, f i j k)]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin N, f i j k)]
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (f i j) N

lemma modes (h : u ≤ t) (v w : Rows) (N : ℕ) :
    ∑ r : Mode N, modeRay v N t r * conj (modeRay w N u r) = cov v w N (t-u) := by
  simp only [Mode,Fintype.sum_prod_type,modeRay,ray_sum h,← sum_div]
  rw [sum_grid (fun i j k => phase N k^(t-u) * symbol v w N i j k) N]
  rfl

lemma inner_complex (h : u ≤ t) (v w : Rows) (N : ℕ) (c d : Color) :
    inner ℂ (vector w N u d) (vector v N t c) =
      if c = d then cov v w N (t-u) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  rw [← modes h]
  by_cases g : c = d
  · subst d
    simp [vector,ite_mul,apply_ite,Finset.sum_ite_eq]
  simp only [if_neg g]
  refine sum_eq_zero fun a _ => sum_eq_zero fun r _ => ?_
  by_cases p : c = a
  · have q : d ≠ a := fun s => g (p.trans s.symm)
    simp [vector,q]
  simp [vector,p]

theorem inner_real (h : u ≤ t) (v w : Rows) (N : ℕ) (c d : Color) :
    ⟪vector v N t c,vector w N u d⟫ = if c = d then (cov v w N (t-u)).re else 0 := by
  rw [real_inner_comm]
  have r (x y : Noise N) : ⟪x,y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    exact sum_congr rfl fun a _ => real_inner_eq_re_inner ℂ (x a) (y a)
  rw [r,inner_complex h]
  split <;> rfl

#print axioms modes
#print axioms inner_complex
#print axioms inner_real

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
