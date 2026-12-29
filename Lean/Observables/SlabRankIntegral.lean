import SlabRankRead

/-!
# Pass varying unit coefficients through the signed integral
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma blend_bound (W : Fin m → Interior N r → ℂ) (c : ∀ i, Continuous (W i)) :
    ∃ B : ℝ, ∀ z : Fin m → ℂ, ‖z‖ = 1 → ∀ x, ‖blend W z x‖ ≤ B := by
  choose b h using fun i => isCompact_univ.exists_bound_of_continuousOn (c i).continuousOn
  refine ⟨∑ i, b i,fun z q x => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm z i).trans_eq q)).trans
    (h i x (Set.mem_univ _))

lemma blend_cont (W : Fin m → Interior N r → ℂ) (c : ∀ i, Continuous (W i)) (z : Fin m → ℂ) :
    Continuous (blend W z) := continuous_finsetSum _ fun i _ => continuous_const.mul (c i)

lemma central_cont (e : t = r+1+(r+1+r)) (W : Fin m → Interior N r → ℂ)
    (c : ∀ i, Continuous (W i)) (i : Fin m) : Continuous (central e W i) :=
  (c i).comp (by unfold Padding.segment left right;fun_prop)

set_option maxHeartbeats 600000 in
lemma blend_limit (v : 0 ≤ β) (l : ℕ) (e : (N 2).val = r+1+r+1)
    (W : Fin m → Interior N r → ℂ) (c : ∀ i, Continuous (W i))
    {u : ℕ → ℕ} {z : ℕ → Fin m → ℂ} {b : Fin m → ℂ}
    (q : Tendsto u atTop atTop) (a : ∀ j, ‖z j‖ = 1) (h : Tendsto z atTop (𝓝 b)) :
    Tendsto (fun j => (normEntry e β (u j) l (blend W (z j))).re) atTop
      (𝓝 (rawNorm e β l (blend W b)).re) := by
  obtain ⟨B,y⟩ := blend_bound W c
  have bound (j) := y (z j) (a j)
  have p : 0 ≤ B := (norm_nonneg _).trans (bound 0 (early e (fun _ => 1)))
  have t : Tendsto (fun j => normEntry e β (u j) l (blend W (z j))) atTop
      (𝓝 (rawNorm e β l (blend W b))) := by
    apply tendsto_integral_of_dominated_convergence
      (bound := fun U : Field N => ‖(dirac U).det ^ l‖ * B * B)
    · intro j
      have g : Continuous (charge (N:=N) β (u j) l) :=
        ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
          (dirac_continuous.matrix_det.pow l))
      have w := (blend_cont W c (z j)).measurable
      exact ((g.measurable.mul (w.comp (early_meas e))).mul
        (Complex.continuous_conj.measurable.comp (w.comp (late_meas e)))).aestronglyMeasurable
    · exact (((dirac_continuous.matrix_det.pow l).norm.mul_const B).mul_const B
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    · intro j
      filter_upwards with U
      rw [charge,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (polynomial_pos v _ U).le]
      exact mul_le_mul (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
        (bound j _) (norm_nonneg _) (norm_nonneg _)) (bound j _) (norm_nonneg _) (by positivity)
    filter_upwards with U
    have w (x) : Tendsto (fun j => blend W (z j) x) atTop (𝓝 (blend W b x)) :=
      tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.tendsto.comp h).mul_const _
    simp only [density,determinant,Int.natAbs_natCast,charge]
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((polynomial_limit β U).comp q)).mul_const _).mul (w _)).mul
      (Complex.continuous_conj.continuousAt.tendsto.comp (w _))
  exact (Complex.continuous_re.tendsto _).comp t

#print axioms blend_bound
#print axioms blend_cont
#print axioms central_cont
#print axioms blend_limit

end YMCS.Marked.Padding
