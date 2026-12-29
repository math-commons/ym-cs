import CrossLocalRate

/-!
# Transfer a real polynomial comparison through the signed integral

The reference time t, the occupied slab m and the tap lengths can all
differ. A common finite-cutoff reader is used for every length.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
variable {N : Shape} {β a : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {e : Cut N r} {D E : ℝ}
open Chart Torus.Bridge.Strip
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {s t l u v : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable {f g : Chart.Probe}


variable {T : Mat I} {c : ℝ}

variable {δ : ℝ} {ι : Type}

lemma kernel_pairing (A : Mat I) (z : Cut.Frame T) (c : ℝ) (s : ℕ) :
    (c:ℂ)^s * (A*T^s).trace =
      ∑ i, (z.Uᴴ*A*z.U) i i * (((c*z.e i)^s:ℝ):ℂ) := by
  rw [read_trace z,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]

theorem weighted_trace (z : Cut.Frame T) (b : 0 ≤ c) (q : ∀ i, c * z.e i ≤ 1) (A : Mat I)
    (S : Finset ι) (a : ι → ℝ) (L : ι → ℕ) (r : ℕ)
    (e : ∀ x ∈ Set.Icc (0:ℝ) 1, |∑ j ∈ S, a j * x^(L j)| ≤ δ*x^r) :
    ‖∑ j ∈ S, (a j:ℂ) * ((c:ℂ)^(L j) * (A*T^(L j)).trace)‖ ≤
      ‖A‖ * (δ * (c^r * (T^r).trace.re)) := by
  simp only [kernel_pairing A z c,mul_sum]
  rw [sum_comm,z.trace,Complex.ofReal_re,mul_sum,mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have v := entry_op (z.Uᴴ * A * z.U) i i
  rw [CStarRing.norm_mul_mem_unitary _ (frame_unit z),
    CStarRing.norm_mem_unitary_mul _ (frame_star z)] at v
  have w := e _ ⟨mul_nonneg b (z.nn i),q i⟩
  simp_rw [show ∀ j, (a j:ℂ) * ((z.Uᴴ*A*z.U) i i * (((c*z.e i)^(L j):ℝ):ℂ)) =
      (z.Uᴴ*A*z.U) i i * ((a j:ℂ) * (((c*z.e i)^(L j):ℝ):ℂ)) from fun _ => mul_left_comm ..]
  rw [← mul_sum]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [norm_mul,Complex.norm_real,← mul_pow]
  exact mul_le_mul v w (abs_nonneg _) (norm_nonneg _)

lemma oriented_sum (k : ℤ) (S : Finset ι) (b : ι → ℝ) (q : ℂ) (x : ι → ℂ) :
    ∑ i ∈ S, (b i:ℂ) * oriented k (q * x i) =
      oriented k (q * ∑ i ∈ S, (b i:ℂ) * x i) := by
  by_cases h : k < 0
  · simp only [oriented,if_pos h,map_mul,map_sum,Complex.conj_ofReal,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  · simp only [oriented,if_neg h,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem reader_poly {j : ℕ} (A : Reader β k j u v) (b : 0 ≤ β) (p : 0 < t) (g : 0 < r)
    (P : Device) (w : ‖A.matAt P‖^2 ≤ D * factor β k j t u v m)
    (S : Finset ι) (a : ι → ℝ) (L : ι → ℕ)
    (e : ∀ x ∈ Set.Icc (0:ℝ) 1, |∑ i ∈ S, a i * x^(L i)| ≤ δ*x^r) :
    let Z := Chart.signedSum β k.natAbs j
    let y := fun n => Real.exp (resizeLog Z t n u v)
    ‖∑ i ∈ S, (a i:ℂ)*((y (m+L i):ℂ)*A.scalarAt m (L i) P)‖^2 ≤
      D * (δ*y r)^2 := by
  let Z := Chart.signedSum β k.natAbs j
  let c := discount (Z (dim t u v)) t
  have ht := A.exactRead.2.1
  have z : (A.H.T^t).trace.re = Z (dim t u v) := by rw [ht t p,Complex.ofReal_re]
  have q := Cut.frame A.H.positive
  have x : 0 ≤ c := (discount_pos ..).le
  have f := weighted_trace q x (eigen_contract q p (signed_pos b _ _ _) z) (A.matAt P) S a L r e
  rw [ht r g,Complex.ofReal_re] at f
  dsimp only
  simp_rw [A.disc_read b]
  rw [oriented_sum,orient_norm,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg x,
    disc_ratio (signed_pos b _ _ _)]
  refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg x _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left f (pow_nonneg x _)) 2).trans ?_
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (discounted_cost w) (sq_nonneg _)

theorem integral_poly {F : Input → ℂ} (h : Estimate β k t u v m F D)
    (b : 0 ≤ β) (p : 0 < t) (g : 0 < r)
    (S : Finset ι) (a : ι → ℝ) (L : ι → ℕ) (l : ∀ i ∈ S, 0 < L i)
    (e : ∀ x ∈ Set.Icc (0:ℝ) 1, |∑ i ∈ S, a i * x^(L i)| ≤ δ*x^r) :
    ‖∑ i ∈ S, (a i:ℂ)*normalTrace β k t u v (m+L i) F‖^2 ≤
      D * (δ*weight β k t u v r)^2 := by
  obtain ⟨P,x,f⟩ := h
  let A := choose b k u v
  obtain ⟨c,z,d⟩ := f A
  let y := fun (j i : ℕ) => Real.exp (resizeLog (Chart.signedSum β k.natAbs j) t i u v)
  have q : Tendsto (fun j => ∑ i ∈ S,
      (a i:ℂ) * ((y j (m+L i):ℂ)*(A j).scalarAt m (L i) P)) atTop
      (𝓝 (∑ i ∈ S, (a i:ℂ)*normalTrace β k t u v (m+L i) F)) := by
    apply tendsto_finsetSum
    intro i hi
    exact ((penalty_limit b k t (m+L i) u v).rexp.ofReal.mul
      (x.trace_limit b (l i hi) A)).const_mul _
  exact le_of_tendsto_of_tendsto' (q.norm.pow 2)
    (z.mul (((penalty_limit b k t r u v).rexp.const_mul δ).pow 2))
    (fun j => reader_poly (A j) b p g P (d j) S a L e)

#print axioms kernel_pairing
#print axioms weighted_trace
#print axioms oriented_sum
#print axioms reader_poly
#print axioms integral_poly

end YMCS.Marked.XJ.Match.GapContinuation
