import AxialEnergyRun
import DepthDescription

/-! Strengthening of AxialEnergyRun from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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

def TrialRealization (s₁ s₂ : Scale l 1 1) (R K t a d q τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n H₀ : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ) :=
  ∃ u : Ledger z, u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧
    Axial.Sharp l u C₂ C₃ n ∧
    Trace s₁ s₂ R K t τ L T C₂ k cuts n H₀ u ∧
    ∀ i ≤ n, PhysicalAt s₁ s₂ R K t a d q τ cuts k i u

/-- Physical windows, uniform row estimates, four-source increment
and a global estimate for the centered loss on their signed support. -/
def TrialEnergyRun (s₁ s₂ : Scale l 1 1) (R K t a b c r d τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n H₀ : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ) :=
  ∃ u : Ledger z, u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧ Sharp l u C₂ C₃ n ∧
    Trace s₁ s₂ R K t τ L T C₂ k cuts n H₀ u ∧
    (∀ i < n, RowStep l (z i) (z (i+1))) ∧
    ∀ i ≤ n, ∃ (I J : Laws (z i).grid) (T' : Profile (z i).grid)
      (plan : Schedule (Recorded t c b k u) s₁ s₂ R K t c τ cuts
        (z 0).grid (z 0).coupling k i (z i) I J T'),
      Schedule.every (Localized t a b d k u) plan ∧
      Schedule.every (Energy C₃ r t s₂.r) plan ∧
      Energy C₃ r t s₂.r i (z i) J ∧
      OnLedger (z i) u k i I J ∧
      (∫ V, I.a V ∂prior (z i).grid) = YMCS.Torus.Z (z 0).grid (z 0).coupling k ∧
      ∀ p, Fits p l C₂ C₃ z n → Schedule.ready p plan →
        Comparison.Grid p (original z k) I J (z i).coupling ∧
        (i = n → Terminal p (original z k) I J (z i).coupling → Calibrated l C₂ C₃ u k n)

theorem trial_energy_run {H₀ : ℕ} {s₁ s₂ : Scale l 1 1} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
    (res : Reserve t a b c r s₂ ε) (ad : a < d) (hd : d < 1) (p₃ : 0 ≤ C₃)
    (pos : ∀ j ≤ n, 0 < (z₀ j).coupling)
    (data : TrialRealization s₁ s₂ R K t a d q τ L₀ T₀ C₂ C₃ k n H₀ z₀ W cuts)
    (cut : Propagation.Assembly.Moving.Sequence.Cut ε n z₀ cuts) :
    TrialEnergyRun s₁ s₂ R K t a b c r d τ L₀ T₀ C₂ C₃ k n H₀ z₀ W cuts := by
  obtain ⟨book,w,prices,π,sharp,tr,phys⟩ := data
  have seq := steps phys
  refine ⟨book,w,prices,π,sharp,tr,seq,?_⟩
  intro i hi
  obtain ⟨I,J,_,run,_⟩ := phys i hi
  obtain ⟨old⟩ := Schedule.select run
  have lim (j) (hj : j < i) := (cut j (hj.trans_le hi)).2.trans res.cut
  obtain ⟨Y,T,new,_,live⟩ := repatch res.live res.strict.le res.stays ad lim old
  have en := energy_induction p₃ prices π res ad hd pos hi new live
  have a₀ := new.run.forget.realized.1
  refine ⟨I,Y,T,new,live,en,new.last en,⟨a₀,
    read_loss prices hi res.live.le res.strict new.run⟩,a₀.canonical.2.2.2,?_⟩
  intro p f paid
  refine ⟨propagate seq sharp prices res.live res.strict new f hi paid,?_⟩
  intro eq
  subst i
  exact calibrate prices seq sharp res.live res.strict new f paid

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
