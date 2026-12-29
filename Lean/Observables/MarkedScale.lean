import MarkedSigned

/-!
# Apply an arbitrary positive scale to each empty half
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {ι : Type} [Fintype ι]

def scaled (β : ℝ) (l a b : ℕ) (w : ℕ → ℝ) (r s : ℕ) : ℝ :=
  w r * w s * mass β l a b r s

lemma scaled_pair (w : ℕ → ℝ) (s : ι → ℕ) (x : ι → ℂ) (z : ℝ) (L : ℝ)
    (u : ℂ) (p : 0 < L) (B : ι → ι → ℝ) :
    z^2 * (u.re *
      (∑ i, ∑ k, conj (x i*w (s i))*(x k*w (s k)) * (B i k : ℂ)).re) =
    (u / (L:ℂ)).re * (z*z*L) *
      (∑ i, ∑ k, conj (x i)*x k * ((w (s i)*w (s k)*B i k : ℝ) : ℂ)).re := by
  rw [Complex.div_ofReal_re]
  have h (i k : ι) : conj (x i*w (s i))*(x k*w (s k)) * (B i k : ℂ) =
      conj (x i)*x k * ((w (s i)*w (s k)*B i k : ℝ) : ℂ) := by
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [h]
  field_simp

theorem scaled_exterior (v : 0 ≤ β) (l a b r : ℕ) (s : ι → ℕ)
    (f : Port a b r → ℂ) (c : Continuous f) (x : ι → ℂ) (w : ℕ → ℝ) :
    ‖∑ i, x i * scaled β l a b w r (s i) *
        LengthChange.avg (LengthChange.count a b r (s i)) β l f‖^2 ≤
    LengthChange.square (LengthChange.count a b r r) β l f * scaled β l a b w r r *
      (∑ i, ∑ k, conj (x i)*x k * scaled β l a b w (s i) (s k)).re := by
  have u := signed_exterior v l a b r s f c (fun i => x i * w (s i))
  have y (i) : x i * scaled β l a b w r (s i) *
        LengthChange.avg (LengthChange.count a b r (s i)) β l f =
      (w r:ℂ) * (x i * w (s i) * rawEntry (LengthChange.count a b r (s i)) β l f) := by
    have e : (mass β l a b r (s i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (strict_trace _ v _).2.ne'
    rw [averaged v,scaled]
    push_cast
    field_simp
  simp_rw [y]
  rw [← Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,squared v]
  refine (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq ?_
  exact scaled_pair w s x (w r) _ _ (strict_trace _ v _).2 (fun i k => mass β l a b (s i) (s k))

#print axioms scaled_pair
#print axioms scaled_exterior

end YMCS.Marked.InfiniteBox.Cylinder
