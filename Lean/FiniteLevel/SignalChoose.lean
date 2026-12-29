import SignalBuild
/-!
# Genuine ladders exist at every depth under the original size test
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



open Filter

def PureLadders (p : Setup l τ k) (γ K V C ρ : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop,
    ∀ M, WindowSize a V F M → ∀ n, ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (I J : Laws M),
      ∃ path : Ladder p γ K A C ρ W n (M:=M) F Y I J, Genuine path


theorem PureLadders.forget (h : PureLadders p γ K V C ρ) : HasLadders p γ K V C ρ := by
  intro a ha
  obtain ⟨A,b,t⟩ := h a ha
  refine ⟨A,b,?_⟩
  filter_upwards [t] with F e M s n
  obtain ⟨N,W,Y,I,J,path,_⟩ := e M s n
  exact ⟨N,W,Y,I,J,⟨path⟩⟩

theorem choose_pure (s : PressureWindow p (p.dataAt γ K) σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m' : ℕ+} (ready : ReadyAlong p (p.dataAt γ K) m' D C E K₀)
    (hl : 32 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ) (rg : RateRange p m ρ) :
    ∃ V : ℝ, 0 < V ∧ PureLadders p γ K V (p.rate D) ρ := by
  obtain ⟨V,w,t⟩ := all_grids s j₀ ready hl g rg
  refine ⟨V,w,fun a ha => ?_⟩
  obtain ⟨A,u,e⟩ := t a ha
  refine ⟨A,u,?_⟩
  filter_upwards [e] with F h M size n
  have q := h _ le_rfl M size
  obtain ⟨z,_,m₁,b,_,run,pre,get⟩ := ready.2.1 n M F q.large
  obtain ⟨book,_,prices,_,sharp,seq,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,_⟩ := seen n le_rfl
  obtain ⟨ad,ball⟩ := get (by rw [m₁]; exact q.enough) book I J T plan prices loc
  subst M F
  exact ⟨_,_,_,I,J,genuine_ladder plan prices seq sharp le_rfl ready.1 pre (by omega)
    ht g en (ball _ le_rfl) ad h le_rfl size⟩

#print axioms PureLadders.forget
#print axioms choose_pure

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
