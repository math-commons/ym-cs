import ForwardProxy
import ForwardFiber
import PhysicalMove
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)


open Forest (Captures physical_enter Chord SmallFrames)
variable {E' : Branch l M β τ P} {s₀ a w D₄ L₃ : ℝ}

/-- Even if a stored move was justified using different witnesses,
the center and the entire fiber agree with any core on the common disk. -/
theorem Move.recovers (p : Move s₁ s₂ R K t b ε δ B E' W₀)
    (c : AtCore B P Q E q m H r D) (cover : Covers t q d)
    (v : ‖u‖ ≤ b) (small : ‖u‖ < d) :
    E'.center (expPoint t u) = E.center (expPoint t u) := by
  obtain ⟨q₀,d₀,_,_,_,_,_,_,_,Y,_,_,_,_,_,_,_,_,_,core,gate,wide,l,_,rep,_⟩ := p.data
  exact (center_readback gate wide core (v.trans_lt l) rep).trans
    (center_readback gate cover c small rep).symm

theorem Move.fiber (p : Move s₁ s₂ R K t b ε δ B E' W₀)
    (c : AtCore B P Q E q m H r D) (cover : Covers t q d)
    (v : ‖u‖ ≤ b) (small : ‖u‖ < d) (Z : CoreForm E t u) :
    Identifies W₀ Z ε (δ/ε) := by
  have e := p.recovers c cover v small
  have k := fun W => (p.returns.cut u v W).1
  unfold CoreForm at k
  rw [e] at k
  exact k Z

lemma Move.capture (p : Move s₁ s₂ R K t b ε δ B E' W₀)
    (c : AtCore B P Q E q m H r D) (cover : Covers t q d)
    (inside : ∀ V : Field M, Small s₀ V → ∃ u, ‖u‖ ≤ b ∧ ‖u‖ < d ∧ V = expPoint t u)
    (z : ∀ V, Small s₀ V → Small (w/2) (E.center V))
    (f : Rooted E q α L₃) (i : 0 ≤ r) (j : 0 ≤ α)
    (log : Chord w a) (ht : 0 < ε) (y : 0 ≤ L₃) (k : 0 ≤ a)
    (cap : D*(L₃*a) ≤ δ) : Captures W₀ s₀ w := by
  intro V v₀ T tree small
  obtain ⟨u,ub,ud,rfl⟩ := inside V v₀
  have s := cover.2.2 ud
  obtain ⟨W,_⟩ := (c.kinetic.matched.2.2.1 _ s).2
  exact physical_enter (p.fiber c cover ub ud W) (z _ v₀)
    (c.kinetic.weighted _ s W) (f _ s W) i j log ht y k cap tree small

end
end YMCS.Torus.Vacuum.Slice.Continuation
