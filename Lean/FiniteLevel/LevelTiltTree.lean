import LevelTiltControl
import EnergyPrice
/-!
# Two-sided cap estimates pay the energy moment without dividing by a signed mass
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}

theorem price_tree {F : Field M → ℝ} (wide : Forest.Wide M) (a₁ : Forest.Prices c D)
    (e : Forest.Envelope F t s C (κ+2*c^2) a₀)
    (ha : 0 ≤ a₀) (h : 1 ≤ t) (j : 16 ≤ s*t)
    (p₀ : ∀ U, 0 ≤ F U) (m : Integrable F (prior M)) (g : ∀ k U, F (rotate k U) = F U) :
    Integrable (Forest.tilted F κ t) (prior M) ∧
    (∫ U, Forest.tilted F κ t U ∂prior M) ≤
      exp (treePrice M t C a₀ D) * ∫ U, F U ∂prior M := by
  have b₀ : t = (√t)^2 := (sq_sqrt (zero_le_one.trans h)).symm
  have ht₀ : 1 ≤ √t := one_le_sqrt.mpr h
  have low := e.lower wide a₁ ha ht₀ b₀ j p₀ m g
  have up := e.upper wide a₁ ht₀ b₀ p₀ m
  have k := unmatched (C := C) (d := a₀) M a₁.price b₀
  refine ⟨up.1,up.2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr k) (p₀ 1)).trans ?_)⟩
  rw [exp_add,← mul_assoc,mul_comm _ (exp (treePrice M t C a₀ D))]
  exact mul_le_mul_of_nonneg_left low (exp_pos _).le

theorem flat_orbit (s : ℝ) (g : Frames M) (U : Field M) :
    rotate g U ∈ Noise.region M s ↔ U ∈ Noise.region M s := by
  have eq (x i j) : defect (face (rotate g U) x i j) = defect (face U x i j) := by
    rw [face_rotated]
    exact congrArg (fun z : ℂ => 1-z.re/2)
      (conjugated_trace (g x) (face U x i j).val)
  simp only [Noise.region,Set.mem_setOf_eq,Forest.flat,eq]

#print axioms price_tree
#print axioms flat_orbit

end YMCS.Level.PureGuard
