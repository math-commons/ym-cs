import MeanSquares
/-!
# Exact spatial trace defect from the averaged holonomy distance
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0)

def size (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0)
    (C : Spatial N) := (metric (law e a)).d ((randomLinks N).along C.point C.word) 1

lemma size_nn (C : Spatial N) : 0 ≤ size e a C := lpNorm_nonneg

lemma size_eq (C : Spatial N) :
    (size e a C)^2 = ∫ X, 2 * (1 - (C.eval X).re) ∂(law e a) := by
  rw [size,square]
  apply integral_congr_ae
  filter_upwards with X
  rw [evaluate]
  change ‖(C.hol (Spatial.fill X)).val-1‖^2 = _
  rw [wilson_norm]
  exact congrArg (fun r : ℝ => 2*(1-r)) (C.half (Spatial.fill X)).symm

lemma size_trace (C : Spatial N) :
    (size e a C)^2 = 2 * ‖expectation β l C.value - 1‖ := by
  have h := marginal_eq e l β a.even a.beta.le C.cont
  simp only [C.actual] at h
  change expectation β l C.value = ∫ X, C.eval X ∂(law e a) at h
  let f := fun X => 1 - (C.eval X).re
  have v : 0 ≤ ∫ X, f X ∂(law e a) := integral_nonneg fun X =>
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (C.bound _))
  have y : (1:ℂ) - expectation β l C.value = ↑(∫ X, f X ∂(law e a)) := by
    rw [h,← integral_complex_ofReal]
    have u : (1:ℂ) = ∫ _ : Plane.Links N, (1:ℂ) ∂(law e a) := by simp
    rw [u,← integral_sub (integrable_const _) (C.cont.integrable_of_hasCompactSupport
      (.of_compactSpace _) (μ:=law e a))]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    have r : ((C.eval X).re:ℂ) = C.eval X := Complex.conj_eq_iff_re.mp (C.real _)
    simp only [f,Complex.ofReal_sub,Complex.ofReal_one,r]
  rw [norm_sub_rev,y,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg v,size_eq,integral_const_mul]

lemma size_bound (C : Spatial N) (b : C.balanced) :
    size e a C ≤ (C.word.length:ℝ)^2 * Real.sqrt (2*motion β 4) :=
  (randomLinks N).fill (metric (law e a)) C.point (Real.sqrt_nonneg _) C.word b
    (fun _ _ i j => all_faces e a _ i j)

#print axioms size_nn
#print axioms size_eq
#print axioms size_trace
#print axioms size_bound

end YMCS.Torus.WilsonLoop.Average
