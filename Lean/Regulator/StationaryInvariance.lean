import StationaryTracePair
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

include ht p₀ old a q₁ sp cut small ang in
theorem log_invariant :
    ∃ D : Domain M, Invariant D (t/2) (stationaryLog T Z Λ) := by
  obtain ⟨m,K,_,_,j⟩ := controlled_near l ht
  obtain ⟨b,p,f⟩ := match_forms B old ht (j old B)
  have e := evaluate_centers hr B sp T cut small ang p₀
  let D : Domain M := ⟨_,(near_small (M := M) p).and e⟩
  refine ⟨D,?_⟩
  rintro _ _ ⟨hv,hu,g,U,d,w,rfl,rfl⟩ y
  have s := w.2
  rw [f.1 U g d.1 w.1] at s
  have b := f.2.2.2 U g d.1 w.1
  rw [← Scalar.read _ _ hv,← Scalar.read _ _ hu,stationaryLog,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Scalar.read,Scalar.read]
  exact stationary_log_pair hr B g i a q₁ sp T d.2 s b hu hv

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
