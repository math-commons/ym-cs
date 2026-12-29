import CurlColors
/-!
# Whitening with independent real coordinates for real and imaginary link modes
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

abbrev Mode (N : ℕ) := Fin N × Fin N × Fin N × Fin 3
abbrev Noise (N : ℕ) := EuclideanSpace ℂ (Color × Mode N)

def scale (N i j k : ℕ) := Real.sqrt ((N:ℝ)^3 * denom N i j k)
def ray (v : Rows) (N i j k t : ℕ) (a : Fin 3) :=
    phase N k ^ t * v N i j k a / (scale N i j k : ℂ)

def modeRay (v : Rows) (N t : ℕ) (r : Mode N) :=
    ray v N r.1 r.2.1 r.2.2.1 t r.2.2.2

def vector (v : Rows) (N t : ℕ) (c : Color) : Noise N :=
    WithLp.toLp 2 fun r => if c = r.1 then modeRay v N t r.2 else 0

lemma phase_cancel (h : u ≤ t) (N k : ℕ) :
    phase N k ^ t * conj (phase N k ^ u) = phase N k ^ (t-u) := by
  rw [← Nat.sub_add_cancel h,pow_add,map_pow,mul_assoc,← mul_pow,unit,one_pow,mul_one,Nat.add_sub_cancel]

lemma scale_sq (N i j k : ℕ) : (scale N i j k:ℂ) * (scale N i j k:ℂ) =
    (N:ℂ)^3 * (denom N i j k:ℂ) := by
  have h : 0 ≤ denom N i j k :=
    add_nonneg (add_nonneg (omega_nn _ _) (omega_nn _ _)) (omega_nn _ _)
  rw [← Complex.ofReal_mul,← pow_two,scale,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

lemma ray_product (h : u ≤ t) (v w : Rows) (N i j k : ℕ) (a : Fin 3) :
    ray v N i j k t a * conj (ray w N i j k u a) =
      phase N k^(t-u) * (v N i j k a * conj (w N i j k a)) /
        ((N:ℂ)^3 * (denom N i j k:ℂ)) := by
  rw [ray,ray,map_div₀,map_mul,Complex.conj_ofReal,div_mul_div_comm,scale_sq,
    ← phase_cancel h]
  ring

lemma ray_sum (h : u ≤ t) (v w : Rows) (N i j k : ℕ) :
    ∑ a, ray v N i j k t a * conj (ray w N i j k u a) =
      phase N k^(t-u) * symbol v w N i j k / (N:ℂ)^3 := by
  simp only [ray_product h,← sum_div,← mul_sum,symbol,gram]
  ring

#print axioms scale_sq
#print axioms phase_cancel
#print axioms ray_product
#print axioms ray_sum

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
