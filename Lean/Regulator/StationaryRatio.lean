import ParentAllocation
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
  {T₁ T₂ : WilsonFree.Input (fine l M) (AngleSlot M)}
  {V₁ : WilsonFree.Coeff (fine l M) (AngleSlot M)}
  (g : WilsonFree.Base (TwoFields.corners l M) s₁.r s₁.K s₁.ρ T₁ V₁)
  (small : WilsonFree.Fits (TwoFields.corners l M) s₁.disk.data.pos.le T₂ 1)
  (b₁ : encodes t s₁.ρ T₁ (spread l))
  (b₂ : encodes t s₁.ρ T₂ B.center)

def RelativeGerm {N : Shape} (t : ℝ) (k : ℤ) (A C : Field M → Field N)
    (Y : AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M),
    determinant k (A U) ≠ 0 ∧ determinant k (C U) ≠ 0 ∧
    determinant k (A U) * Complex.exp (sumAt Y (Link.angular (t/2) U)) = determinant k (C U)

def comparison (l : ℕ+) (k : ℤ) (σ : ℝ)
    (T₁ : WilsonFree.Input (fine l M) (AngleSlot M))
    (V₁ : WilsonFree.Coeff (fine l M) (AngleSlot M))
    (T₂ : WilsonFree.Input (fine l M) (AngleSlot M)) :=
  collect l (WilsonFree.localLog k σ T₁ V₁ T₂)

def localCost (s : Scale l m₁ H₁) (k : ℤ) :=
  (l.val:ℝ)^3 * ((k.natAbs:ℝ) * 8 * WilsonFree.size s.r s.K s.ρ)

include g small in
theorem comparison_price :
    AnalyticHistory.fits s₁.disk.data.pos (comparison l k₁ s₁.ρ T₁ V₁ T₂) (localCost s₁ k₁) := by
  exact collect_price s₁.disk.data.pos _
    (mul_nonneg (by positivity) (WilsonFree.size_nn s₁.disk)) (WilsonFree.site_cost g small k₁)

include g small b₁ b₂ in
theorem comparison_ratio :
    RelativeGerm t k₁ (spread l) B.center (comparison l k₁ s₁.ρ T₁ V₁ T₂) := by
  filter_upwards [b₁,b₂,Link.inside (M := M) (t/2)] with U h j p
  obtain ⟨u,hu,r⟩ := h p
  obtain ⟨v,hv,s⟩ := j p
  have f := WilsonFree.ratio g small (WilsonFree.unit_real _ p) hu hv k₁
  rw [r,s] at f
  have d := WilsonFree.denominator g hu k₁
  rw [r] at d
  refine ⟨d,by rw [← f]; exact mul_ne_zero d (Complex.exp_ne_zero _),?_⟩
  simp only [sumAt,← Scalar.read _ _ p]
  change _ * Complex.exp (AnalyticHistory.total (collect l _) (unitPoint _ p)) = _
  rw [collect_sum]
  exact f
end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
