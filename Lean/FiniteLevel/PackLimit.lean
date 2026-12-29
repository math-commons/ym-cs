import PackRead
/-!
# Passage from polynomial plaquette factors to the signed Wilson expectation
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


lemma read_limit (v : 0 ≤ β) (l : ℕ) (e : (N 2).val = r+1+r+1)
    {f g : Interior N r → ℂ} (a : Continuous f) (b : Continuous g) :
    Tendsto (fun j => read e (charge β j l) f g) atTop
      (𝓝 (read e (density β l) f g)) := by
  obtain ⟨C,A⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨D,B⟩ := isCompact_univ.exists_bound_of_continuousOn b.continuousOn
  unfold read
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Torus.Field N => ‖(dirac U).det ^ l‖ * C * D)
  · intro j
    have c : Continuous (charge (N:=N) β j l) :=
      ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow l))
    exact ((c.measurable.mul (a.measurable.comp (early_meas e))).mul
      (Complex.continuous_conj.measurable.comp (b.measurable.comp (late_meas e)))).aestronglyMeasurable
  · exact (((dirac_continuous.matrix_det.pow l).norm.mul_const C).mul_const D).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [charge,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (polynomial_pos v j U).le]
    have q := A (early e U) (Set.mem_univ _)
    refine mul_le_mul ?_ (B (late e U) (Set.mem_univ _)) (norm_nonneg _) ?_
    · exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
        q (norm_nonneg _) (norm_nonneg _)
    · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans q)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _).mul_const _

def readings (a b r : ℕ) (H : Torus.Field (rect a b r r) → ℂ)
    (f : S → Port a b r → ℂ) (i j : S) :=
  read (count a b r r) H (f i) (f j)

omit [Fintype S] in
lemma readings_limit (v : 0 ≤ β) (l : ℕ)
    {f : S → Port a b r → ℂ} (c : ∀ i, Continuous (f i)) :
    Tendsto (fun j => readings a b r (charge β j l) f) atTop
      (𝓝 (readings a b r (density β l) f)) := by
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    read_limit v l (count a b r r) (c i) (c j)

lemma diag_cont : Continuous (totalDiag (S:=S)) := by
  unfold totalDiag
  fun_prop

lemma cost_cont : Continuous (fun p : (S → S → ℂ) × (S → S → ℂ) => crossCost p.1 p.2) := by
  unfold crossCost
  fun_prop

#print axioms read_limit
#print axioms readings_limit
#print axioms diag_cont
#print axioms cost_cont
end YMCS.Marked.FiniteLevel.Packing
