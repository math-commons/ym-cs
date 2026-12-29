import GridComparison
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

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (ds : Disk t J₀) (ang : J₀*t ≤ 1) (ht : 0 < τ)
  (dr : s₁.r ≤ r*(1/l.val))
variable {L₁ : ℝ} (ht₁ : 0 < t)

def signedRows (k : ℤ) (Y : AnalyticHistory.Family M) : AnalyticHistory.Family M :=
  fun x => WilsonFree.level k (Y x)

lemma read_signed (v : RealAngles M) (hv : Box v) (F : OutputSeries M) :
    Scalar.value (WilsonFree.level k₁ F) v =
    (k₁.natAbs:ℝ) • (if k₁ < 0 then star (Scalar.value F v) else Scalar.value F v) := by
  have e := WilsonFree.reflect_eval _ (WilsonFree.unit_real v hv) F
  change evaluate (Scalar.realTest v hv) _ = star (evaluate (Scalar.realTest v hv) _) at e
  rw [← Scalar.read _ _ hv,← Scalar.read _ _ hv,WilsonFree.level,map_smul]
  split <;> simp [e]

lemma signed_price {F : AnalyticHistory.Family M} (p : Eligible h t K F) :
    Eligible h t (k₁.natAbs*K) (signedRows k₁ F) := by
  obtain ⟨w,D,d⟩ := p
  refine ⟨fun y => ?_,D,?_⟩
  · rw [signedRows,WilsonFree.level_cost]
    exact mul_le_mul_of_nonneg_left (w y) (by positivity)
  intro u v a y
  rw [signedRows,read_signed k₁ _ a.1,read_signed k₁ _ a.2.1,d _ _ a]

lemma signed_detector {N : Shape} {U : Field M} {V : Field N} {z : ℂ}
    (a : (dirac U).det * z = (dirac V).det) :
    determinant k₁ U * (if k₁ < 0 then star z else z)^k₁.natAbs = determinant k₁ V := by
  rw [determinant,determinant,← a,← mul_pow]
  split
  · rw [star_mul,mul_comm]
  · rfl

theorem signed_grid (f : Grid l h t 1 K) : Grid l h t k₁ (k₁.natAbs*K) := by
  intro M
  obtain ⟨Y,p,s⟩ := f M
  refine ⟨signedRows k₁ Y,signed_price h k₁ p,?_⟩
  filter_upwards [s,Link.inside (M := M) (t/2)] with U y hu
  simp [determinant] at y
  refine ⟨pow_ne_zero _ ?_,?_⟩
  · split
    · exact star_ne_zero.mpr y.1
    exact y.1
  · have z := WilsonFree.level_exp k₁ _ (WilsonFree.unit_real _ hu) Y
    simp only [sumAt,← Scalar.read _ _ hu] at y
    simp only [sumAt,signedRows,← Scalar.read _ _ hu]
    exact (congrArg (determinant k₁ U * ·) z).trans
      (signed_detector (U := U) (V := spread l U) k₁ y.2)

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
