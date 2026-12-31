import ParitySourceLadder
/-!
# Choosing one setup with full signed source data at every depth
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
open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

open Forest.Fold (roomier)

open Filter

def SourceLadders (p : Setup l τ k) (γ K V C ρ : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop,
    ∀ M, WindowSize a V F M → ∀ n, ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (I J : Laws M),
      ∃ path : Ladder p γ K A C ρ W n (M:=M) F Y I J, SourcePath path

theorem SourceLadders.pure (h : SourceLadders p γ K V C ρ) : PureLadders p γ K V C ρ := by
  intro a ha
  obtain ⟨A,b,t⟩ := h a ha
  refine ⟨A,b,?_⟩
  filter_upwards [t] with F e M s n
  obtain ⟨N,W,Y,I,J,path,g⟩ := e M s n
  exact ⟨N,W,Y,I,J,path,g.genuine⟩

theorem choose_sources (s : PressureWindow p (p.dataAt γ K) σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m' : ℕ+} (ready : ReadyAlong p (p.dataAt γ K) m' D C E K₀)
    (hl : 32 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ) (rg : RateRange p m ρ) :
    ∃ V : ℝ, 0 < V ∧ SourceLadders p γ K V (p.rate D) ρ := by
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
  exact ⟨_,_,_,I,J,source_ladder plan prices seq sharp le_rfl ready.1 pre (by omega)
    ht g en (ball _ le_rfl) ad h le_rfl size⟩

open YMCS.Descent in
theorem joint_sources (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
        ∃ S : LadderScheme l τ k, P₀ S.setup.s₂.r S.setup.t ∧ ReferenceAt S.setup ∧
          SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e k P₀ c₀
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl i
  have a := (g l o (by omega) j).2
  have trial := iteration_small P₀ c₀ (by omega) ht x sm (fun n => (a n).1) k
  obtain ⟨q,γ,A,C,μ,E,H₀,gate,ok,w,ready⟩ := setup_small trial
  obtain ⟨p,m,f,b,u,bound₀,r₀⟩ := inner_small ok w gate ready
  have r := trial_equips r₀
  obtain ⟨_,D,_,_,_,s⟩ := r.ready_along hl ht b
  let m₀ : ℕ+ := ⟨p.m+58,by omega⟩
  obtain ⟨ρ,y,t,_⟩ := r.calibrate (m:=m₀) hl ht b (by unfold m₀; simp) (by unfold m₀; simp)
  obtain ⟨_,_,h,_,win⟩ := actual_window (by omega) ht b
  obtain ⟨V,v,aa⟩ := choose_sources win h s hl ht y t
  have a := aa.pure.forget
  have z := a.returns y
  have pos := reduced_pos l y
  rw [show reduced l ρ = 64*(reduced l ρ/64) by ring] at z
  let cap : CapScheme l τ k :=
    ⟨p,γ,A,reduced l ρ/64,by positivity,⟨C,μ,b⟩,⟨m,f⟩,YMCS.Marked.XJ.Match.Compatible.return_words z (by positivity) v⟩
  refine ⟨⟨cap,p.rate D,V,ρ,v,y,rfl,a⟩,bound₀,?_,aa⟩
  exact reference_of_mass p (t.mass (by omega) ht y (by unfold m₀; simp))

#print axioms SourceLadders.pure
#print axioms choose_sources
#print axioms joint_sources

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
