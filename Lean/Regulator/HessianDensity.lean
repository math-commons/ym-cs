import HessianComplex
import SmallerRate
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
variable {s₀ : ℝ} (hs : 0 < s₀) (le : s₀ ≤ r)
  {V : SeriesMat l M} (pos : PositiveChart Λ q₀ Z V)

theorem slower_price (Y : AnalyticHistory.Family M) (a : AnalyticHistory.fits h Y C₀)
    (hs : 0 < s₀) (le : s₀ ≤ r) : AnalyticHistory.fits hs Y C₀ := by
  intro y
  exact (WilsonFree.cost_le _ (weights h M y) (fun _ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le Metric.diam_nonneg)) _).trans (a y)

def HessianDensity (B : Branch l M β τ A) (h : 0 < s₀) (t Λ q C : ℝ)
    (Z : SeriesMat l M) (Y : AnalyticHistory.Family M) :=
  AnalyticHistory.fits h Y C ∧ (∃ D, Invariant D (t/2) Y) ∧
  (∃ T, ConversionAt Angular.test (t/2) T ∧ Y = stationaryLog T Z Λ ∧ AngularDet T Y Λ Z) ∧
  (∀ u : RealAngles M, Box u → ∃ O : Op l M, O.IsSymmetric ∧ HighForm.Positive O ∧
    HighForm.Series.Bounds O (Λ*(1-q)) (Λ*(1+q)) ∧ Normalizes Y u Λ O) ∧
  ∀ᶠ U in 𝓝 (1 : Field M),
    ∃ W : Form (bare l M τ (normalizedAction β A) U (B.center U)),
      Normalizes Y (Link.angular (t/2) U) Λ W.op

include h ht p₀ old sp pos cut small a q₁ le ang in
theorem hessian_density :
    HessianDensity B hs t Λ q₀ (logAllowance l r C₀ q₀) Z (stationaryLog T Z Λ) := by
  refine ⟨slower_price h _ (log_price h.le B h a q₁ sp T cut small) hs le,
    log_invariant h.le B old a q₁ sp T cut small ang ht p₀,
    ⟨T,ang,rfl,analytic_normalization h.le B sp T cut small⟩,?_,?_⟩
  · intro u hu
    have hw := enter_box ang u hu (fun i => (row_norm _ _ _ _ cut i).trans small)
    let v := unitPoint _ hw
    obtain ⟨O,d,b,m,e,_⟩ := pos.2.2 v (WilsonFree.unit_real _ hw)
    refine ⟨O,d,b,m,?_⟩
    unfold Normalizes
    rw [read_stationary _ T v hu (read_enter hr _ T cut small ang hu hw)]
    exact positive_determinant hr B a q₁ sp v e
  · filter_upwards [evaluate_centers hr B sp T cut small ang p₀,
      Link.inside (M := M) (t/2)] with U d hu
    exact actual_normalization hr B a q₁ sp T d hu

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
