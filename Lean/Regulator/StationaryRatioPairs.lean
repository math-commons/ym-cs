import StationaryRatio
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

include g small b₁ b₂ old in
theorem comparison_invariant (ht : 0 < τ) :
    ∃ D, Invariant D (t/2) (comparison l k₁ s₁.ρ T₁ V₁ T₂) := by
  obtain ⟨m,K,_,_,n⟩ := controlled_near l ht
  obtain ⟨r,h,f⟩ := match_forms B old ht (n old B)
  let D : Domain M := ⟨_,(near_small (M := M) h).and (b₁.and b₂)⟩
  refine ⟨D,?_⟩
  rintro _ _ ⟨pv,pu,v,U,a,c,rfl,rfl⟩ y
  obtain ⟨y₁,p₁,e₁⟩ := a.2.1 pu
  obtain ⟨y₂,p₂,e₂⟩ := a.2.2 pu
  obtain ⟨y₃,p₃,e₃⟩ := c.2.1 pv
  obtain ⟨y₄,p₄,e₄⟩ := c.2.2 pv
  have w := f.1 _ _ a.1 c.1
  have i := WilsonFree.site_invariant g g small small
    (WilsonFree.unit_real _ pu) (WilsonFree.unit_real _ pv) p₁ p₂ p₃ p₄
    (Slice.expand l M v) (by rw [e₁,e₃,spread_covariant]) (by rw [e₂,e₄,w]) k₁
  rw [← Scalar.read _ _ pv,← Scalar.read _ _ pu,comparison,collect,map_sum,map_sum]
  exact sum_congr rfl fun x _ => i x

def Eligible (h : 0 < r) (t C : ℝ) (Y : AnalyticHistory.Family M) :=
  AnalyticHistory.fits h Y C ∧ ∃ D, Invariant D (t/2) Y

include b₁ b₂ old small in
theorem same_grid (ht : 0 < τ)
    (fit : WilsonFree.Fits (TwoFields.corners l M) s₁.disk.data.pos.le T₁ 1) :
    ∃ Y, Eligible s₁.disk.data.pos t (localCost s₁ k₁) Y ∧ RelativeGerm t k₁ (spread l) B.center Y := by
  obtain ⟨V,f⟩ := WilsonFree.base_exists s₁.disk fit
  exact ⟨_,⟨comparison_price k₁ s₁ f small,
    comparison_invariant B old k₁ s₁ f small b₁ b₂ ht⟩,comparison_ratio B k₁ s₁ f small b₁ b₂⟩

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
