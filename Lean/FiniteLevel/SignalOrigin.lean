import SchurSmallReference
import SchurLayerChain
/-!
# Keeping the microscopic Wilson input on the actual sequence of signed cuts
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover

open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}




variable {W : Laws N} {U₁ U₂ : Laws M} {Y : Field M → ℝ}

def Genuine : {i : ℕ} → {M : Shape} → {F : ℝ} → {Y : Field M → ℝ} →
    {I J : Laws M} → Ladder p γ K A C ρ W i F Y I J → Prop
  | _,M,F,Y,I,J,.bare _ => Y = (fun U => F * Torus.energy U) ∧
      I = Laws.start M F k ∧ J = Laws.start M F k
  | _,_,_,_,_,_,.step old _ _ _ _ _ _ _ _ _ => Genuine old

theorem Genuine.cut {L : Ladder p γ K A C ρ W i F Y U₁ U₂} (h : Genuine L) :
    CutPath l τ p.t p.c p.b p.ε (rateOut p.s₂) γ K k i F Y U₂ := by
  induction L with
  | bare =>
    rw [Genuine] at h
    rw [h.1,h.2.2]
    exact .start _ _
  | step old he rad sq hs form _ _ _ _ ih =>
    rw [Genuine] at h
    exact .next _ _ _ (ih h) he rad sq hs form.1

theorem Genuine.matching {L : Ladder p γ K A C ρ W i F Y U₁ U₂} (h : Genuine L)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (hc : 0 ≤ p.c) :
    ∃ Q, Curvature.Block.SharedChain l τ p.t p.c p.b p.ε (rateOut p.s₂) γ K k i F Q Y U₂ ∧
      Schur.Orbit τ M F Q ∧ (Continuous Y → Solved τ M F Q Y) :=
  Curvature.Block.cut_matching h.cut ht hl hc L.here.pos

#print axioms Genuine.cut
#print axioms Genuine.matching

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
