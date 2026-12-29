import CloverShellSigned
/-! Uniform absolute first moment on each moving box, with a single explicit signed-normalization price. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}

lemma variation_mono {F G : Field N → ℝ} (β : ℝ) (k : ℤ) (b : Continuous F) (d : Continuous G)
    (p : ∀ U, F U ≤ G U) : variationOf β k F ≤ variationOf β k G := by
  have y := (density_continuous (N:=N) β k).norm
  exact div_le_div_of_nonneg_right (integral_mono (int_real (y.mul b)) (int_real (y.mul d))
    fun U => mul_le_mul_of_nonneg_left (p U) (norm_nonneg _)) (norm_nonneg _)

lemma heat_abs (g : 0 ≤ β) (h : PairHeat N β k B) (x : Site N) :
    β * variationOf β k (localHeat x) ≤ ratio N β k * B := by
  have p := local_nn x
  have e : 0 ≤ β * avg (paired β k) (localHeat x) := by
    exact mul_nonneg g (integral_nonneg fun U => mul_nonneg
      (div_nonneg (paired_nonneg β k U) (both_positive g k N).2.le) (p U))
  have t := h x
  have y := e.trans t.2
  have d := mul_le_mul t.1 t.2 e y
  have q := zero_le_one.trans (ratio_one_le g k N)
  apply le_of_sq_le_sq _ (mul_nonneg q y)
  rw [mul_pow,mul_pow]
  have w := mul_le_mul_of_nonneg_right d (sq_nonneg (ratio N β k))
  have j := mul_le_mul_of_nonneg_left (signed_avg g k (local_cont x) p) (sq_nonneg β)
  linarith only [w,j]

lemma Y_heat (g : 0 ≤ β) (U : Field N) (x : Site N) (p : Label) :
    ‖Y β U x p‖ ≤ 2*β*localHeat x U := by
  rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg g,
    Real.norm_eq_abs,mul_assoc,mul_left_comm]
  have q := plaq_le (blades U x)
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left ((average_le _ _).trans (add_le_add (q _) (q _))) g

theorem absolute_first (g : 0 ≤ β) (h : PairHeat N β k B) (x : Site N) (p : Label) :
    variationOf β k (fun U => ‖Y β U x p‖) ≤ 2 * ratio N β k * B := by
  have d : Continuous (fun U => 2*β*localHeat x U) := continuous_const.mul (local_cont x)
  refine (variation_mono β k (Y_continuous β x p).norm d (fun U => Y_heat g U x p)).trans ?_
  have v : variationOf β k (fun U => 2*β*localHeat x U) = 2*β*variationOf β k (localHeat x) := by
    simp only [variationOf,mul_left_comm _ (2*β),integral_const_mul,mul_div_assoc]
  rw [v]
  linarith only [heat_abs g h x]

end YMCS.Marked.Shell
end
