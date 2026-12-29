import HessianNormalization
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

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.SpectralRows
variable (g₁ : Frames M) (j₁ : Free l M)
  (Z₁ Z₂ : Matrix (Slot l M) (Slot l M) ℂ)
variable {Z : SeriesMat l M} {C₀ q₀ : ℝ}
  (v₁ v₂ : Value (AngleSlot M →₀ ℕ))
  (a : 0 ≤ C₀) (q₁ : 0 ≤ q₀)
  (sp : Spectral B t m Λ C₀ q₀ hr Z)
open Conversion YMCS.Ward
variable (T : Fields M) (cut : Rows (fineMark M) (fineMark M) hr c T)
  (small : c ≤ 1) (ang : ConversionAt Angular.test (t/2) T)
variable (ht : 0 < τ) (p₀ : 0 < t) {V₀ : Field M} {U₁ : Field (fine l M)}

def AngularDet (T : Fields M) (Y : AnalyticHistory.Family M) (Λ : ℝ) (Z : SeriesMat l M) :=
  ∀ v : InputValue M, ∃ w : InputValue M,
    (∀ i, w.atM (Finsupp.single i 1) = evaluate v (front T i)) ∧
    AnalyticHistory.total Y v = (1/2:ℝ) • evaluate w (logMat Λ Z).trace ∧
    Complex.exp (AnalyticHistory.total Y v)^2 *
      (Λ⁻¹ • Jacobian.read w Z).det = 1

include sp cut small in
theorem analytic_normalization : AngularDet T (stationaryLog T Z Λ) Λ Z := by
  intro v
  have n := row_norm _ _ _ _ (front_bound hr l cut small)
  let w := YMCS.Occurrence.character (fun i => evaluate v (front T i))
    (fun i => (contract _ _).trans (n i))
  have p (i) : evaluate v (front T i) = w.atM (Finsupp.single i 1) :=
    (YMCS.Occurrence.point (fun i => evaluate v (front T i))
      (fun i => (contract _ _).trans (n i)) i).symm
  have u (F : OutputSeries M) : evaluate v (subst F (front T)) = evaluate w F := by
    have a := (Evaluation.test v).hasSum (exists_action _ n F).1.hasSum
    have b := (Evaluation.test w).hasSum (AbsoluteSeries.reconstruct F)
    exact a.unique (b.congr_fun fun m => AbsoluteComposition.reads F _ v w p m)
  have e : AnalyticHistory.total (stationaryLog T Z Λ) v =
      (1/2:ℝ) • evaluate w (logMat Λ Z).trace := by
    simp only [AnalyticHistory.total,stationaryLog,halfLog,logEntry,map_sum,map_smul,u,
      sum_fiberwise,← Finset.smul_sum]
    rw [TraceSeries.trace_read,Matrix.trace,Fintype.sum_prod_type]
    rfl
  refine ⟨w,fun i => (p i).symm,e,?_⟩
  rw [e,← sp.det w,pow_two,← Complex.exp_add,← Complex.exp_add,Complex.real_smul]
  push_cast
  rw [show (1/2:ℂ)*evaluate w (logMat Λ Z).trace +
    1/2*evaluate w (logMat Λ Z).trace + -evaluate w (logMat Λ Z).trace = 0 by ring,
    Complex.exp_zero]
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
