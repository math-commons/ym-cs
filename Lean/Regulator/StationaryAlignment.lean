import LiftAtCenter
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

open YMCS.Ward Conversion
variable {m₁ H₁ : ℝ} {s₁ : Scale l m₁ H₁} {k₁ : ℤ} {z : ℝ}
  {S : AnalyticHistory.Map (fine l M) M} {V : SeriesMat l M}
  {G₁ : JointSource l M} {L₂ : JointLift l M}
  {B : Branch l M β τ A} (p₀ : 0 < t)
  (lifted : LiftGerm B t z V L₂) (ok : TestedRows s₁ B S V t z k₁ R K G₁ L₂)
  (D₂ : Domain (fine l M))
variable {D₃ : Domain M}
  (ht : 0 < τ)

def AlignedCenters (B : Branch l M β τ A) (S : AnalyticHistory.Map (fine l M) M)
    (D : Domain (fine l M)) (E : Domain M) (r : ℝ) :=
  Tracks D E r S ∧ (∀ U, U ∈ E.carrier → localInterior D r (B.center U)) ∧
  ∀ U g, U ∈ E.carrier → rotate g U ∈ E.carrier →
    B.center (rotate g U) = rotate (expand l M g) (B.center U) ∧
    Previous (normalizedAction β A) (B.center U) g

theorem AlignedCenters.restrict {D₄ : Domain M}
    (a : AlignedCenters B S D₂ D₃ r) (s : D₄.carrier ⊆ D₃.carrier) :
    AlignedCenters B S D₂ D₄ r :=
  ⟨fun u w h => a.1 u w (related_widen _ s h),fun U h => a.2.1 U (s h),
    fun U g h k => a.2.2 U g (s h) (s k)⟩

include p₀ lifted ok old ht in
theorem align_centers :
    ∃ E : Domain M, AlignedCenters B S D₂ E (t/2) := by
  obtain ⟨m,K,_,_,n⟩ := controlled_near l ht
  obtain ⟨r,p,a⟩ := match_forms B old ht (n old B)
  obtain ⟨D,s,ft⟩ := faithful_near p₀ D₂
  have h := (center_tends B).eventually (local_interior D (t/2))
  have j := stationary_fields p₀ lifted ok D
  let E : Domain M := ⟨_,(near_small (M := M) p).and (h.and j)⟩
  refine ⟨E,?_,?_,fun U g b c => ⟨a.1 U g b.1 c.1,a.2.2.2 U g b.1 c.1⟩⟩
  · rintro _ _ ⟨_,_,g,U,b,c,rfl,rfl⟩
    obtain ⟨x,m₁,f₁⟩ := c.2.2
    obtain ⟨y,m₂,f₂⟩ := b.2.2
    have t₁ := b.2.1.self_of_nhds
    have t₂ := c.2.1.self_of_nhds
    have e := a.1 U g b.1 c.1
    have z : Related D (t/2) (Link.angular (t/2) (B.center (rotate g U)))
        (Link.angular (t/2) (B.center U)) :=
      ⟨t₂.2,t₁.2,expand l M g,_,t₁.1,by rw [← e]; exact t₂.1,by rw [e],rfl⟩
    exact ⟨x,y,related_widen _ s (related_trans _ ft m₁ (related_trans _ ft z (related_back _ m₂))),f₁,f₂⟩
  · intro U b
    filter_upwards [b.2.1] with V q
    exact ⟨s q.1,q.2⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
