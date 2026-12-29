import DeckPrefix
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

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


theorem path_of_prefix
    (pre : PrefixBounds s₁ s₂ τ t b c R K δ r D T₀ k n z₀)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => δ) N β₀ k i
      v I₁ J₁ T') :
    CutPath l τ t c b δ (rateOut s₂) r D k i v.coupling v.action J₁ := by
  induction plan with
  | start v _ _ tag =>
    have w := pre.init
    rw [← recorded_level tag] at w
    rw [w.2.2]
    exact .start _ _
  | @next j M β C A G F B I J T E W ε past e _ sq hs m tag ih =>
    obtain ⟨rad,y⟩ := cut_of_move pre bal hi past e sq m tag
    exact .next B E W (ih (Nat.le_of_succ_le hi)) e rad sq hs y

variable {w₀ : ℕ} {W S₁ : ∀ i, Sub (z₀ i) (z₀ (i+1))}

/-- The bound on the full classical density is independent of the
initial coupling and of the number of ordinary integrations. -/
lemma reached_cost (hl : 2 ≤ l.val) (tune : Tuned R D₀ K ρ δ₀)
    (past : Level.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n v)
    (g : 0 < n) (a : Site v.grid) :
    ‖v.rows a‖ ≤ priceAt K R ρ := by
  rcases v with ⟨M,β,C,A,F⟩
  change Route l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n M β C A F at past
  cases past with
  | first => omega
  | next path _ w _ _ =>
    exact (boundNorm _ _).trans ((full_cost hl tune path.ends.2 w) a)

lemma prepared (hl : 2 ≤ l.val) (tune : Tuned R D₀ K ρ δ₀) (ht : 0 < τ) (pc : 0 < c) (cb : c < b)
    (ker : ∃ q, GoodKernel l q ∧ Covers t q b) (e : s₂.r = s₁.r)
    (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
    (cp : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
      (z₀ i) (z₀ (i+1)) (S₁ i) (W i))
    (low : ∀ j < n, temperature (z₀ (j+1)) ≤ ε)
    (ready : ∀ u, 0 < u → u ≤ ε →
      ∃ T, TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) T ∧ T.t = u ∧ T.δ = ε) :
    PrefixBounds s₁ s₂ τ t b c R K ε r (max (scaleLog l r Λ θ) (priceAt K R ρ)) T₀ k n z₀ := by
  refine ⟨past.1,pc,cb,ker,e,?_,?_,fun i b y j =>
    (reached_cost hl tune (past.2.1 i b) y j).trans (le_max_right _ _)⟩
  · intro i hi β C A P G m B E V ε δ f
    obtain ⟨k,x⟩ := link_costs ht (cp i hi) m f
    exact ⟨k,fun u g W i j => (x u g W i j).trans (le_max_left _ _)⟩
  intro j hj
  have pos := (Schur.history (tower_properties
    (Slice.data (Route.ends _ _ (past.2.1 (j+1) hj)).1).2.1).1).1
  exact ready _ (inv_pos.mpr (Real.sqrt_pos.mpr pos)) (low j hj)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
