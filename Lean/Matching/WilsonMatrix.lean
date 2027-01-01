import OrderedCurl
/-!
# Symmetric Wilson form for any linear section of the curvature
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical Matrix ContDiff RealInnerProductSpace
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Curvature.Block
open YMCS.AnalyticHistory.Powers (Face)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.CloverTail.Moments
open Vacuum Vacuum.Slice ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Variation YMCS.Ward
open YMCS.Marked.XJ.Match.Compatible.Carry
variable {m : ℕ+}

open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Vacuum.Slice.ScoreRows.Propagation.VacuumDensity.Mixed.Infinitesimal

abbrev Lift (m : ℕ+) := Flux m →L[ℝ] Fourier.Config m

def Section (U : Lift m) := ∀ A, curvature m (U (curvature m A)) = curvature m A

theorem section_exists (m : ℕ+) : ∃ U : Lift m, Section U := Wilson.curl_section m

variable (U : Lift m)
def linkMap : Dir m →L[ℝ] Vars (cube m) :=
  (Wilson.pack (cube m)).comp (U.comp (readFlux m))

def phaseMatrix : Mat (Ix m) :=
  Matrix.of fun i j => D₂ Wilson.odd 0 (linkMap U (basis i)) (linkMap U (basis j)) / 2

theorem phase_symm : (phaseMatrix U)ᵀ = phaseMatrix U := by
  ext i j
  exact congrArg (· / 2) (Wilson.odd_smooth.isSymmSndFDerivAt_of_omega
    (linkMap U (basis j)) (linkMap U (basis i)))

theorem phase_unused (x : Point m) (i j c : Axis) (d : j ≤ i) (f : Ix m) :
    phaseMatrix U (((x,i),c),j) f = 0 := by
  have h : linkMap U (basis (((x,i),c),j)) = 0 := by
    simp only [linkMap,ContinuousLinearMap.comp_apply,unused x i j c d,map_zero]
  simp only [phaseMatrix,Matrix.of_apply,h,map_zero,zero_apply,zero_div]

theorem phase_value (a : Dir m) :
    quad (phaseMatrix U) a = Wilson.quadratic (cube m) (U (readFlux m a)) := by
  have e : linkMap U a = ∑ i, a i • linkMap U (basis i) := by
    exact (congrArg (linkMap U) (basis_sum a)).symm.trans
      (by rw [map_sum]; simp only [map_smul])
  change _ = D₂ Wilson.odd 0 (linkMap U a) (linkMap U a) / 2
  rw [e]
  simp only [YMCS.CloverTail.Moments.quad,dotProduct,Matrix.mulVec,phaseMatrix,Matrix.of_apply,
    map_sum,map_smul,_root_.sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem phase_form (u : Section U) :
    YMCS.CloverTail.Moments.Form ordered (phaseMatrix U) (Wilson.quadratic (cube m)) := by
  refine ⟨phase_symm U,fun z => ?_⟩
  have e : Wilson.quadratic (cube m) 0 = 0 := by
    simp only [Wilson.quadratic,map_zero,zero_div]
  rw [e,sub_zero,phase_value,read_ordered]
  exact Wilson.on_curls _ _ (u z).symm

#print axioms phase_form
#print axioms phase_unused
#print axioms section_exists

end YMCS.Torus.ParityClover.Grid.Cube
end
