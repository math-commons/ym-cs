import WilsonNormal

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real

abbrev Series (J : Type*) := A (J →₀ ℕ)
abbrev Coeff (N : Shape) (J : Type*) := Matrix (State N) (State N) (Series J)

structure Warrant (r K : ℝ) : Prop where
  pos : 0 < r
  sm : r ≤ 1
  bound : 0 < K
  available : ∀ (N : Shape) {J : Type} (p : J → Point N 1),
    ∃ V : Coeff N J, V * embed _ (dirac (1 : Field N)) = 1 ∧
      embed _ (dirac (1 : Field N)) * V = 1 ∧ Rows (actual site p pos.le) V K

lemma scale_free (N : Shape) (J : Type) :
    embed (J →₀ ℕ) (free N) = (1/5 : ℝ) • embed _ (dirac (1 : Field N)) := by
  ext i j
  simp only [embed,Matrix.map_apply,free,Matrix.smul_apply,← Complex.coe_smul (1/5 : ℝ),
    Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_smul]

theorem uniform_propagator : ∃ r K, Warrant r K := by
  obtain ⟨k,hk⟩ := choosePower (θ := 1-(1/5:ℝ)^2/2) (q := 99/100)
    budget_pos (by norm_num) (by norm_num)
  let r : ℝ := ((k+1:ℝ)*2)⁻¹
  have hp : 0 < r := by unfold r; positivity
  have sm : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have e : (k+1:ℝ)*(2*r) = 1 := by rw [← mul_assoc]; exact mul_inv_cancel₀ (by positivity)
  let C := price 4 r 0
  have cp : 0 < C := price_pos hp
  let K := C * (1-(99/100 + C*(budget*0)))⁻¹ * budget
  have kp : 0 < K := by
    unfold K
    rw [mul_zero,mul_zero,add_zero]
    exact mul_pos (mul_pos cp (by norm_num)) budget_pos
  refine ⟨r,|(1/5:ℝ)| * K,hp,sm,by positivity,?_⟩
  intro N J p
  obtain ⟨V,a,b,c⟩ := KernelInverse.solve site p hp.le (free N) (by norm_num : (1/5:ℝ) ≤ 1)
    (by norm_num) (bounded N) lower budget_pos.le (by norm_num) budget_pos.le hk
    (by rw [e]; exact normal_row) (adjoint_row hp.le sm) cp.le (site_shell hp)
    le_rfl (KernelRows.zero _) (by norm_num)
  rw [add_zero,scale_free,mul_smul_comm] at a
  rw [add_zero,scale_free,smul_mul_assoc] at b
  refine ⟨(1/5 : ℝ) • V,?_,?_,KernelRows.scale c _⟩
  · rw [smul_mul_assoc,a]
  · rw [mul_smul_comm,b]


end
end YMCS.Torus.WilsonFree
