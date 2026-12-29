import SignedFiveLayers
/-! Nested spectral projections in the original heat space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

def spectral (D : Cut.Frame T) (f : I → ℝ) : Mat I := D.U * Cut.diag f * D.Uᴴ

def level (D : Cut.Frame T) (t : ℝ) : Mat I := spectral D (upperMask D.e t)

lemma spectral_heat (D : Cut.Frame T) : spectral D D.e = T := D.split.symm

lemma spectral_zero (D : Cut.Frame T) : spectral D 0 = 0 := by
  simp [spectral,Cut.diag]

lemma spectral_linear (D : Cut.Frame T) (x y : I → ℝ) (a : ℝ) :
    spectral D (a • x + y) = (a:ℂ) • spectral D x + spectral D y := by
  have e : Cut.diag (a • x + y) = (a:ℂ) • Cut.diag x + Cut.diag y := by
    ext i j
    by_cases t : i = j
    · subst j
      simp [Cut.diag]
    simp [Cut.diag,t]
  rw [spectral,spectral,spectral,e,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

lemma level_small (D : Cut.Frame T) (t : ℝ) : ‖level D t‖ ≤ 1 := by
  rw [level,spectral,CStarRing.norm_mul_mem_unitary _ (frame_star D),
    CStarRing.norm_mem_unitary_mul _ (frame_unit D),Cut.diag,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simp only [upperMask]
  split <;> simp

lemma level_full (D : Cut.Frame T) : level D (-1) = 1 := by
  have e : Cut.diag (upperMask D.e (-1)) = (1 : Mat I) := by
    ext i j
    by_cases t : i = j
    · subst j
      have z : -1 < D.e i := lt_of_lt_of_le (by norm_num) (D.nn i)
      simp [Cut.diag,upperMask,z]
    simp [Cut.diag,t]
  rw [level,spectral,e,Matrix.mul_one,D.right]

end YMCS.Marked.Shell.LocalPhase
end
