import SignalEndpoint
/-!
# A common signed path for the two shifts, the octet and the finite axial trace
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




open Filter YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.Separated
open YMCS.Marked.FiniteLevel.MixedUV.Shell YMCS.MarkedIntegral
variable {S : LadderScheme l τ k} {δ R ε : ℝ} {W : Laws N} {I J : Laws M}
  {Y : Field M → ℝ} {path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J}

open YMCS.Curvature.Block YMCS.Curvature.Block.Frame
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

def sideAt (l : ℕ+) (q j : ℕ) := l^j * nested l q
def lag (l : ℕ+) (q j p : ℕ) := 2*(l.val^q * l.val^(j-p))


theorem count_at (l : ℕ+) (q : ℕ) {j p : ℕ} (u : p ≤ j) :
    (sideAt l q j).val = 8*l.val^p*lag l q j p ∧ 2 ≤ lag l q j p := by
  obtain ⟨n,h,b,_⟩ := axial_counts l q u
  have a : (nested l q).val*l.val^j = 8*l.val^p*lag l q j p := by
    change 16*l.val^q*l.val^j = _
    nth_rw 1 [← Nat.add_sub_of_le u]
    rw [pow_add]
    unfold lag
    ring
  have t : n = lag l q j p := Nat.eq_of_mul_eq_mul_left (by have := l.prop; positivity)
    (h.symm.trans a)
  rw [t] at b
  refine ⟨?_,b⟩
  change l.val^j*(nested l q).val = _
  rw [mul_comm]
  exact a

def Capture (δ K ε : ℝ) (q p : ℕ) (path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J)
    (y y' : ℂ) :=
  p ≤ i ∧
  ∃ (u v z : Fin 8 → ℂ) (t : StartMark 8) (ψ : Fin 8 → Field M → ℂ),
    (∀ j, SingleAt δ ε path (u j)) ∧ (∀ j, SingleAt δ ε path (v j)) ∧
    (∀ j, ‖z j‖ ≤ K - 2) ∧ Travel δ path t ψ ∧
    (∀ j U, ‖ψ j U - (u j*v j + z j)‖ ≤ ε) ∧
    (∀ j, ‖t.read {j} - y‖ ≤ ε) ∧ ‖t.read univ - y'‖ ≤ ε ∧
    ∃ (b : ℝ) (s : Frame τ (Torus.cube (sideAt l q i)) (F*l.val^i)
        (Schur.wilson (Torus.cube (sideAt l q i)))),
      Frame.Trace τ s (pairInput (sideAt l q i) (F*l.val^i) (lag l q i p)) (z 0) b ∧ b ≤ ε

theorem Capture.test {q p : ℕ} {y y' : ℂ} (s : Capture δ K ε q p path y y')
    (a : ReadyAt S M F δ A R) (hl : 2 ≤ l.val) (ht : 0 < τ) (b : BudgetAt R δ F K ε) :
    PairedTest R δ F K ε y y' := by
  obtain ⟨o,u,v,z,t,ψ,g,h,r,w,f,x,e,d,T,m,y⟩ := s
  obtain ⟨j,k,a⟩ := land_eight a hl b g h r w f
  have eq := count_at l q o
  exact ⟨t,_,j,x,e,u 0,v 0,z 0,k,a,rfl,sideAt l q i,l.val^p,lag l q i p,eq.1,
    pow_pos l.prop _,eq.2,_,τ,d,T,ht,m,y⟩

#print axioms count_at
#print axioms Capture.test

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
