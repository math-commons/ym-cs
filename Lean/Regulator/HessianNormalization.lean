import HessianRealLog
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

theorem read_stationary (v : InputValue M) (hu : Box u)
    (f : ∀ F, Scalar.value (subst F (front T)) u = evaluate v F) :
    sumAt (stationaryLog T Z Λ) u = (1/2:ℝ) • evaluate v (logMat Λ Z).trace := by
  have y (j : Free l M) := read_half u j T (Z := Z) (Λ := Λ) v hu f
  simp only [sumAt,stationaryLog,← Scalar.read u _ hu,map_sum]
  simp only [Scalar.read,y,sum_fiberwise,← Finset.smul_sum]
  rw [TraceSeries.trace_read,Matrix.trace,Fintype.sum_prod_type]
  rfl

def Normalizes (v : AnalyticHistory.Family M) (u : RealAngles M) (Λ : ℝ) (O : Op l M) :=
  ∃ d : ℝ, 0 < d ∧ Complex.exp (sumAt v u) = d ∧ (d:ℂ)^2 * (Λ⁻¹ • mat O).det = 1

include a q₁ sp in
theorem actual_normalization
    (d : StationTest A β τ t Z T V₀ U₁) (hu : Box (Link.angular (t/2) V₀)) :
    ∃ W₀ : Form (bare l M τ (normalizedAction β A) V₀ U₁),
      Normalizes (stationaryLog T Z Λ) (Link.angular (t/2) V₀) Λ W₀.op := by
  obtain ⟨v,W₀,h₀,f⟩ := d
  refine ⟨W₀,?_⟩
  unfold Normalizes
  rw [read_stationary _ T v hu f]
  exact positive_determinant hr B a q₁ sp v h₀

include sp a q₁ cut small ang in
theorem disk_normalization {V : SeriesMat l M} (pos : PositiveChart Λ q₀ Z V)
    (hu : Box u) :
    ∃ O : Op l M, O.IsSymmetric ∧ HighForm.Positive O ∧
      Jacobian.read (unitPoint _ (enter_box ang u hu
        (fun i => (row_norm _ _ _ _ cut i).trans small))) Z = mat O ∧
      Normalizes (stationaryLog T Z Λ) u Λ O := by
  have hw := enter_box ang u hu (fun i => (row_norm _ _ _ _ cut i).trans small)
  let v := unitPoint _ hw
  obtain ⟨O,d,b,_,e,_⟩ := pos.2.2 v (WilsonFree.unit_real _ hw)
  refine ⟨O,d,b,e,?_⟩
  unfold Normalizes
  rw [read_stationary _ T v hu (read_enter hr _ T cut small ang hu hw)]
  exact positive_determinant hr B a q₁ sp v e

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
