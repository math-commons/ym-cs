import SignalRoom
/-!
# One fixed physical cube, arbitrary stopping counts and exact axial displacements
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

variable {S : LadderScheme l τ k} {δ R : ℝ}

def nested (l : ℕ+) (q : ℕ) : ℕ+ := 16 * l^q

theorem Stops.cube (t : Stops S z δ) (hz : 0 < z) (h : δ ≤ reduced l S.rate₀/8)
    (hl : 1 < l.val) :
    ∃ A R : ℝ, ∃ᶠ F : ℝ in atTop, ∃ q : ℕ, (↑(nested l q).val : ℝ) = z*F ∧
      ReadyAt S (Torus.cube (nested l q)) F δ A R := by
  obtain ⟨A,R,a⟩ := t.ready hz h
  obtain ⟨B,w⟩ := eventually_atTop.mp a
  have m : (1:ℝ) < l.val := by exact_mod_cast hl
  have u := ((tendsto_pow_atTop_atTop_of_one_lt m).const_mul_atTop
      (show (0:ℝ) < 16 by norm_num)).atTop_div_const hz
  refine ⟨A,R,frequently_atTop.mpr ?_⟩
  intro b
  obtain ⟨q,g⟩ := (u.eventually (eventually_ge_atTop (max b B))).exists
  obtain ⟨v,y⟩ := max_le_iff.mp g
  have e : (↑(nested l q).val:ℝ) = z * (16*(l.val:ℝ)^q/z) := by
    rw [mul_div_cancel₀ _ hz.ne']
    change (↑(16*l.val^q:ℕ):ℝ) = _
    push_cast
    rfl
  exact ⟨_,v,q,e,w _ y _ (fun _ => e)⟩

theorem axial_counts (l : ℕ+) {j p : ℕ} (q : ℕ) (u : p ≤ j) :
    ∃ n : ℕ, (nested l q).val*l.val^j = 8*l.val^p*n ∧ 2 ≤ n ∧ Even n := by
  let a := l.val^q * l.val^(j-p)
  have pos := l.prop
  have b : 0 < a := by unfold a; positivity
  refine ⟨2*a,?_,by omega,even_two_mul _⟩
  change 16*l.val^q*l.val^j = _
  nth_rw 1 [← Nat.add_sub_of_le u]
  rw [pow_add]
  unfold a
  ring

#print axioms Stops.cube
#print axioms axial_counts

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
