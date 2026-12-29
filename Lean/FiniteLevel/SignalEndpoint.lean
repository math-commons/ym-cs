import SignalShift
/-!
# Uniform control of pair fields from the sixteen shifted one-point tests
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

def SingleAt (δ ε : ℝ) (path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W i F Y I J)
    (u : ℂ) : Prop :=
  ∃ (G : Shape) (V : Laws G) (f : Field G → ℂ) (ψ : Fin 1 → Field M → ℂ),
    Travel δ path (displaced V f u) ψ ∧ Bounded f ∧ V.trace ≠ 0 ∧
    V.normalizedProbe f = 0 ∧ ∀ j U, ‖ψ j U‖ ≤ ε

structure BudgetAt (R δ F K ε : ℝ) : Prop where
  pos : 0 < δ
  eps : 0 ≤ ε
  small : ε ≤ 1
  cap : 2 ≤ K
  first : decay δ F ≤ 1/2
  price : Separated.price 1 R δ F ≤ 1/2
  final : ε * Separated.variation R δ F ≤ 1/2

theorem SingleAt.bound {u : ℂ} (s : SingleAt δ ε path u) (a : ReadyAt S M F δ A R)
    (hl : 2 ≤ l.val) (b : BudgetAt R δ F K ε) : Shift R δ F K ε u ∧ ‖u‖ ≤ 1 := by
  obtain ⟨G,V,f,ψ,t,m,r,g,h⟩ := s
  have k : 1 ≤ K := le_trans (by norm_num) b.cap
  have e : Shift R δ F K ε u := by
    refine ⟨_,a.land hl t (fun j U => (h j U).trans (b.small.trans k)) (fun _ => ?_) ?_,
      displaced_read m r g _⟩
    · simpa using zero_le_one.trans k
    intro j U
    simpa using h j U
  exact ⟨e,shift_unit e b.pos b.first k b.eps b.price b.final⟩

theorem land_eight (a : ReadyAt S M F δ A R) (hl : 2 ≤ l.val) (b : BudgetAt R δ F K ε)
    {u v z : Fin 8 → ℂ} {t : StartMark 8} {ψ : Fin 8 → Field M → ℂ}
    (left : ∀ j, SingleAt δ ε path (u j)) (right : ∀ j, SingleAt δ ε path (v j))
    (cost : ∀ j, ‖z j‖ ≤ K - 2) (route : Travel δ path t ψ)
    (osc : ∀ j U, ‖ψ j U - (u j*v j + z j)‖ ≤ ε) :
    Arrival R δ F K ε t (fun j => u j*v j + z j) ∧
    Shift R δ F K ε (u 0) ∧ Shift R δ F K ε (v 0) := by
  have g := fun j => (left j).bound a hl b
  have h := fun j => (right j).bound a hl b
  have r (j) : ‖u j*v j+z j‖ ≤ K - 1 := by
    have q := mul_le_mul (g j).2 (h j).2 (norm_nonneg _) zero_le_one
    have w := norm_add_le (u j*v j) (z j)
    rw [norm_mul] at w
    linarith only [w,q,cost j]
  refine ⟨a.land hl route ?_ (fun j => (r j).trans (by linarith)) osc,(g 0).1,(h 0).1⟩
  intro j U
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (ψ j U) (u j*v j+z j) 0
  rw [sub_zero,sub_zero] at h₀
  linarith only [h₀,osc j U,r j,b.small]

#print axioms SingleAt.bound
#print axioms land_eight

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
