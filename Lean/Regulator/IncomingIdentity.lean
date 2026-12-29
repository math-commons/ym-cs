import RestorationUnits
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}



def DensityGerm {M : Shape} (A : Field M → ℝ) (J : Field M → ℂ)
    (k : ℤ) (c : ℂ) (t : ℝ) (N : YMCS.AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M), J U =
    c * Complex.exp (-(A U:ℂ) + sumAt N (YMCS.Ward.Link.angular (t/2) U)) * determinant k U

lemma regular_at_one (M : Shape) (k : ℤ) :
    ∀ᶠ U in 𝓝 (1:Field M), determinant k U ≠ 0 := by
  obtain ⟨_,_,_,_,w⟩ := WilsonFree.window_exists
  exact (near_small w.pos).mono fun _ h => WilsonFree.physical_nz w h k

theorem restore_factor (hb : 0 < β) (he : 0 < ε) (step : β*ε^2 = (l.val:ℝ))
    (den : determinant k U ≠ 0) (g : ℂ)
    (link : J (displace l M U (injection O z x).ofLp) =
      c * Complex.exp (-(A (displace l M U (injection O z x).ofLp):ℂ) + g) *
        determinant k (displace l M U (injection O z x).ofLp)) :
    let Z := displace l M U (injection O z x).ofLp
    J Z * (Real.exp ((distance l M U W - distance l M Z W) / (τ*ε^2)):ℂ)
      * haarSin (injection O z x) * restoreHigh z ε x =
      c * Complex.exp (-(A U:ℂ)) * determinant k U *
      (physicalFactor (Slice.bare l M τ (normalizedAction β A) W U) k U ε z O x *
        Complex.exp g) := by
  dsimp only [physicalFactor,restoreHigh]
  rw [link,← Complex.ofReal_inv,← Complex.ofReal_mul,restoration hb he step]
  exact restore_scalar den g

end
end YMCS.Torus.Vacuum.Slice.Continuation
