import PlanarIntegral
import ParityGaussian
/-!
# Identify the two plane integrals with the finite clover sums
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

lemma symmetric (h : 0 < N) (n : ℕ) (k : Pair) :
    input false N n k = n * (sample N n k + sample N n k.swap) / 2 := by
  simp only [input,line,Bool.false_eq_true,if_false,evenLine,avg,filt,fold_eq h,sample,mode,
    Fourier.omega,Prod.fst_swap,Prod.snd_swap]
  rw [add_comm (lap ((k.2:ℝ)/N)) (lap ((k.1:ℝ)/N))]
  ring

lemma sum_swap (N : ℕ) (f : Pair → ℝ) :
    ∑ k ∈ box N, f k.swap = ∑ k ∈ box N, f k := by
  rw [box,sum_product,sum_product,sum_comm]
  rfl

lemma even_sum (h : 0 < N) (n : ℕ) :
    ∑ k ∈ box N, input false N n k = n * (∑ k ∈ box N, sample N n k) := by
  simp_rw [symmetric h]
  rw [← sum_div,← mul_sum,sum_add_distrib,sum_swap]
  ring

lemma odd_sum (h : 0 < N) (n : ℕ) :
    ∑ k ∈ box N, input true N n k = ∑ k ∈ box N, Odd.slice N n k := by
  apply sum_congr rfl
  intro k _
  simp only [input,line,if_true,oddLine,filt,fold_eq h,Odd.slice,Fourier.filterAt]

theorem plane_even (d : 0 < D) (q : 0 < n) :
    magnitude (D*n) n = 1 / (D:ℝ)^3 + ∫ x, plane false (D,n) x := by
  rw [plane,step_integral]
  change _ = 1 / (D:ℝ)^3 + (∑ k ∈ box (D*n),input false (D*n) n k) / (D:ℝ)^2
  rw [even_sum (by positivity),magnitude,Nat.cast_mul]
  field_simp

theorem plane_odd (d : 0 < D) (q : 0 < n) :
    Odd.kernel (D*n) n = ∫ x, plane true (D,n) x := by
  rw [plane,step_integral]
  change _ = (∑ k ∈ box (D*n),input true (D*n) n k) / (D:ℝ)^2
  rw [odd_sum (by positivity),Odd.kernel,Nat.cast_mul]
  field_simp

theorem magnitude_limit :
    Tendsto (fun a => magnitude (side a) a.2) atTop (𝓝 (1/(4*π))) := by
  have t := ((tendsto_inv_atTop_zero.comp firstR).pow 3).add (line_integral false)
  rw [zero_pow (by decide : 3 ≠ 0),zero_add] at t
  apply t.congr'
  filter_upwards [both] with a h
  simp only [Function.comp_apply,side,inv_pow,one_div,plane_even (D:=a.1) (n:=a.2)
    (by omega) (by omega)]

theorem odd_kernel_limit :
    Tendsto (fun a => Odd.kernel (side a) a.2) atTop (𝓝 (1/(4*π))) := by
  apply (line_integral true).congr'
  filter_upwards [both] with a h
  exact (plane_odd (D:=a.1) (n:=a.2) (by omega) (by omega)).symm

#print axioms magnitude_limit
#print axioms odd_kernel_limit

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
