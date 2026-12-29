import RadiusScheme
import CellReference

/-!
# Small physical charts and fixed terminal-size reference bounds for the same setup
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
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


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge

open Forest.Fold (roomier)

def ReferenceAt (p : Setup l τ k) :=
  ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 → FixedMass p M ∧ ∀ᶠ β : ℝ in atTop, ∀ n : ℕ,
      let Z := Torus.Z (inputGrid l n M) (β*l.val^n) k
      Z = ↑Z.re ∧ 0 < Z.re ∧
      ∃ (v : Level) (I J : Laws v.grid) (T : Profile v.grid)
        (z : ℕ → Level) (u : Ledger z),
      v.grid = M ∧ v.coupling = β ∧
      Nonempty (Schedule (Recorded p.t p.c p.b k u) p.s₁ p.s₂ p.R p.K p.t p.c τ
        (fun _ => p.ε) (inputGrid l n M) (β*l.val^n) k n v I J T) ∧
      J.mass/4 ≤ Z.re ∧ Z.re ≤ 2*J.mass ∧ J.mass / Z.re ≤ 4

theorem reference_of_mass (p : Setup l τ k)
    (t : ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
      Forest.count M ≤ P*(j:ℝ)^3 → FixedMass p M) : ReferenceAt p := by
  intro P
  filter_upwards [t P] with j g M b c
  refine ⟨g M b c,?_⟩
  filter_upwards [(g M b c).trace,eventually_ge_atTop (0:ℝ)] with β e v n
  obtain ⟨_,x,I,J,T,z,u,r,y,w,f,h⟩ := e n
  have s : 0 ≤ β*l.val^n := by positivity
  obtain ⟨l₀,p₀⟩ := Torus.strict_trace (inputGrid l n M) s k
  refine ⟨l₀,p₀,x,I,J,T,z,u,r,y,w,?_⟩
  have eq : ‖Torus.Z (inputGrid l n M) (β*l.val^n) k‖ =
      (Torus.Z (inputGrid l n M) (β*l.val^n) k).re := by
    conv_lhs => rw [l₀,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p₀]
  rw [eq] at f h
  exact ⟨f,h,(div_le_iff₀ p₀).mpr (by linarith only [f])⟩

open YMCS.Descent in
theorem shared_reference (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∀ P₀ : ℝ → ℝ → Prop, NearZero P₀ →
        ∃ S : LadderScheme l τ k, P₀ S.setup.s₂.r S.setup.t ∧ ReferenceAt S.setup := by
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
  obtain ⟨V,v,a⟩ := select_ladders win h s hl ht y t
  have z := a.returns y
  have pos := reduced_pos l y
  rw [show reduced l ρ = 64*(reduced l ρ/64) by ring] at z
  let cap : CapScheme l τ k :=
    ⟨p,γ,A,reduced l ρ/64,by positivity,⟨C,μ,b⟩,⟨m,f⟩,YMCS.Marked.XJ.Match.Compatible.return_words z (by positivity) v⟩
  refine ⟨⟨cap,p.rate D,V,ρ,v,y,rfl,a⟩,bound₀,?_⟩
  exact reference_of_mass p (t.mass (by omega) ht y (by unfold m₀; simp))

#print axioms reference_of_mass
#print axioms shared_reference

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
