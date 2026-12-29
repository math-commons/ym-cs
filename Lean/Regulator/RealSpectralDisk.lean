import WideRoot
import PositiveDisk

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {p₀ q₀ : ℝ}

variable (T : Op l M) {m γ D₁ : ℝ} {n₀ : ℕ}
open YMCS.SpectralRows

variable {Z V : SeriesMat l M} (v : Value (AngleSlot M →₀ ℕ))

variable {Λ q ε C₀ : ℝ}

lemma read_wide (a : RootSum Λ Z V) (e : Jacobian.read v Z = mat T)
    (b : T.IsSymmetric) (k : HighForm.Series.Bounds T (Λ*(1-q)) (Λ*(1+q)))
    (p : 0 < Λ) (u₀ : q < 1) :
    Jacobian.read v V = mat (HighForm.root b) := by
  ext i j : 2
  have u := read_sum i j v a
  have d := (componentCL i.1 i.2).hasSum
    (HighForm.Series.wide_expansion b k p u₀ (pulse j.1 j.2))
  simp only [read_scaled,read_power,read_argument T v e] at u
  refine u.unique ?_
  convert! d using 1
  funext n
  rw [← mat_power,← mat_scaled]
  rfl

def PositiveChart (Λ q : ℝ) (Z V : SeriesMat l M) :=
  RealSymmetric Z ∧ RealSymmetric V ∧
  ∀ v : Value (AngleSlot M →₀ ℕ), WilsonFree.RealPoint v →
    ∃ T : Op l M, ∃ b : T.IsSymmetric,
      HighForm.Positive T ∧ HighForm.Series.Bounds T (Λ*(1-q)) (Λ*(1+q)) ∧
      Jacobian.read v Z = mat T ∧ Jacobian.read v V = mat (HighForm.root b)

theorem on_real_disk (s : Spectral B t m Λ C₀ q hr Z) (k : 0 < Λ) (p : 0 ≤ q) :
    ∃ V, RootSum Λ Z V ∧
      KernelRows.Rows (geo l M hr) V ((Real.sqrt Λ)⁻¹ * diskCost C₀ q) ∧
      readsRoot B t m Λ Z V ∧ PositiveChart Λ q Z V := by
  obtain ⟨V,a,b,f⟩ := s.root
  have o : readsLeft B t m Λ Z := by
    filter_upwards [f] with u c hu
    obtain ⟨W,r,y,_⟩ := c hu
    exact ⟨W,r,y⟩
  have u := left_symmetry B o
  refine ⟨V,a,b,f,u,root_symmetry B f,?_⟩
  intro v h
  obtain ⟨l,d⟩ := positive_disk hr B v s k p h
  have r := real_op_symm v u
  have e := (real_mat v u h).symm
  refine ⟨_,r,?_,d,e,read_wide _ v a e r d k s.upper⟩
  intro x hx
  exact (mul_pos l (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).trans_le (d x).1

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
