import CloverShellInteriorParents
/-! Gauge covariance of both the face and heat tests, including the predictor fallback. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}

lemma flat_frame (g : Frames M) (V : Field M) (r : ℝ) :
    flat r (rotate g V) ↔ flat r V := by
  simp only [flat,face_rotated,defect_frame]

lemma noise_frame (g : Frames (fine l M)) (U : Field (fine l M)) (V : Field M) (r : ℝ) :
    LowNoise (rotate g U) (rotate (cornersOf l M g) V) r ↔ LowNoise U V r := by
  have j (a b v u : SU) : a*v*b⁻¹*(a*u*b⁻¹)⁻¹ = a*(v*u⁻¹)*a⁻¹ := by group
  simp only [LowNoise,Slice.covariance,Pi.mul_apply,Pi.inv_apply,rotate,j,defect_frame]

lemma core_iff (B : ℝ) (U : Field (fine l M)) (V : Field M) :
    (coreCut l M B).accept U V ≠ 0 ↔
      flat (radius B) U ∧ flat (radius B) V ∧ LowNoise U V (radius B) := by
  refine ⟨inside_core,?_⟩
  rintro ⟨a,b,c⟩
  change (if U ∈ Laws.flatSet _ (radius B) ∧ V ∈ Laws.flatSet _ (radius B) then
    (guardNoise l M (radius B)).accept U V else 0) ≠ 0
  rw [if_pos ⟨a,b⟩]
  exact (if_pos c).trans_ne one_ne_zero

def coreWindow (l : ℕ+) (M : Shape) (B : ℝ) : Window l M where
  region := {z | (coreCut l M B).accept z.1 z.2 ≠ 0}
  borel := (coreCut l M B).meas (measurableSet_singleton (0:ℝ)).compl
  frames g U V _ := by
    have h := noise_frame (expand l M g) U V (radius B)
    rw [corners_expand] at h
    simp only [Set.mem_setOf_eq,core_iff,flat_frame,h]

end
end YMCS.Torus.Vacuum.Forest
