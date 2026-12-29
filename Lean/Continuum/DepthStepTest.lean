import DepthSigned
import DepthSegment

/-! The only asymptotic estimate needed below is for one step on a
fixed pair of tori. No matching of the allocations to sites is required. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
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
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
variable {v w v' w' : Level} {S : Sub v w} {S' : Sub v' w'}
  {g : LawIndex → Rule v w} {g' : LawIndex → Rule v' w'}
  {z₁ z₂ : ℕ → Level} {book : Ledger z₁} {book' : Ledger z₂}
  {m n' r i : ℕ} {η ε δ B₀ : ℝ}

abbrev Record (p : Setup l τ k) (H₀ n : ℕ) {z : ℕ → Level} (u : Ledger z) :=
  Trace p.s₁ p.s₂ p.R p.K p.t τ p.L p.T p.C₂ k (fun _ => p.ε) n H₀ u

abbrev Live (p : Setup l τ k) {H : Shape} (D : ℝ) (x : YMCS.AnalyticHistory.Family H) :=
  RealStored p.s₂.disk.data.pos (p.t/2) D x

abbrev price (p : Setup l τ k) := cellCost p.s₂.r l

def nearSum (p : Setup l τ k) {M : Shape} (ε : ℝ)
    (a b x : YMCS.AnalyticHistory.Family M) :=
  ∀ u : AngleBox M p.c, ‖sumAt a u.val - sumAt b u.val - sumAt x u.val‖ ≤ ε

def evolve {M N : Shape} (S : YMCS.AnalyticHistory.Map M N)
    (g : YMCS.AnalyticHistory.Family M → Addition N) (a : YMCS.AnalyticHistory.Family M) :=
  S.run a + (g a).rows

inductive Physical (p : Setup l τ k) (n : ℕ) (M : Shape) :
    ℝ → YMCS.AnalyticHistory.Map (fine l M) M → Change l M → Prop where
  | intro {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {S : YMCS.AnalyticHistory.Map (fine l M) M} {g : Change l M}
      [LinearOrder (Free l M)] (B : Branch l M β τ A) (T : Parameters)
      (stage : Inputs.Stage l τ n (fine l M) β C A)
      (ok : Solved τ M (β/l.val) (Schur.step l M τ C) B.output)
      (cut : T.δ = p.ε) (temperature : T.t = (Real.sqrt (β/l.val))⁻¹)
      (bill : TwoFields.Coarse.highPrice l T.u = p.C₂)
      (data : TrialData p.s₁ p.s₂ p.R p.K p.t p.L p.T k .signed B S T g) :
      Physical p n M (β/l.val) S g

def comparedStep (p : Setup l τ k) (η B₀ : ℝ) :=
  ∀ (M : Shape) (B D ε : ℝ), 0 < D → 0 < ε →
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ ∀ (n m : ℕ), d ≤ n → d ≤ m →
      ∀ (F : ℝ), B₀ ≤ F → F ≤ B →
      ∀ {S S' g g'}, Physical p n M F S g → Physical p m M F S' g' →
      ∀ (a b x : YMCS.AnalyticHistory.Family (fine l M)),
        Live p (3*p.T/4) a → Live p (3*p.T/4) b → Live p D x →
        nearSum p δ a b x →
        ∃ y E, Live p E y ∧
          YMCS.AnalyticHistory.fits p.s₂.disk.data.pos (y - S.run x) (η*D) ∧
          nearSum p ε (evolve S g a) (evolve S' g' b) y

def pullFamily {M N : Shape} (e : M = N) (x : YMCS.AnalyticHistory.Family N) :
    YMCS.AnalyticHistory.Family M := e.symm ▸ x

lemma pull_live {x : YMCS.AnalyticHistory.Family N} (e : M = N) (v : Live p D x) :
    Live p D (pullFamily e x) := by subst N; exact v

lemma near_begin {a b : YMCS.AnalyticHistory.Family M} (he : 0 < ε) :
    nearSum p ε a b (a-b) := by
  intro u
  have hu := unit_box (u.property.trans (smaller p).le)
  simp only [sumAt,Pi.sub_apply,← Scalar.read _ _ hu,map_sub,sum_sub_distrib,sub_self,norm_zero]
  exact he.le

lemma Record.shorter (h : Record p H₀ (n+1) book) : Record p H₀ n book := by
  obtain ⟨s,c,t,P,ξ,a,b,u,g,r⟩ := h
  exact ⟨fun i hi => s i (by omega),fun i hi => c i (by omega),fun i hi => t i (by omega),
    P,ξ,a,b,u,fun i hi => g i (by omega),fun i hi => r i (by omega)⟩

lemma Record.valid (h : Record p H₀ n book) : 0 < p.T ∧ 0 < H₀ ∧ 0 ≤ price p := by
  obtain ⟨_,_,_,_,_,_,_,u,_⟩ := h
  exact ⟨u.positive,u.size,u.propagation⟩

abbrev Taken (p : Setup l τ k) (n : ℕ) {v w : Level}
    (S : Sub v w) (g : LawIndex → Rule v w) :=
  TrialStep p.s₁ p.s₂ p.R p.K p.t τ p.L p.T p.ε p.C₂ k n S g

lemma Taken.prev (h : Taken p n S g) :
    v.grid = fine l w.grid ∧ v.coupling = w.coupling*l.val := by
  cases h
  exact ⟨rfl,(div_mul_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)).symm⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
