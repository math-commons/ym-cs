import SignalSetup
import PacketVolume
/-!
# A single signed price at all large stopping couplings and every bare depth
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

variable {S : LadderScheme l τ k}

def Stops (S : LadderScheme l τ k) (z δ : ℝ) : Prop :=
  ∃ A R : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop, ∀ M : Shape, WindowSize z (z^3) F M →
    PacketRoom S.setup A S.slope R δ F 0 M F ∧
      ∀ n : ℕ, ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (I J : Laws M),
        ∃ path : Ladder S.setup S.rate S.bound A S.slope S.rate₀ W n (M:=M) F Y I J,
          Genuine path

theorem PureLadders.stops (p : PureLadders S.setup S.rate S.bound S.volume S.slope S.rate₀)
    (hz : 0 < z) (ok : z < sizeLimit S.volume S.slope d) : Stops S z (d*z) := by
  obtain ⟨v,h,_⟩ := volume_rate hz ok
  obtain ⟨A,b,t⟩ := p z hz
  refine ⟨A,S.setup.base+A*z^3,b,?_⟩
  filter_upwards [t,eventually_gt_atTop (0:ℝ)] with F a f M w
  have r := (div_le_iff₀ (pow_pos f 3)).mpr w.2
  have m : WindowSize z S.volume F M :=
    ⟨w.1,w.2.trans (mul_le_mul_of_nonneg_right v (pow_pos f 3).le)⟩
  refine ⟨⟨by simp,add_le_add_right (mul_le_mul_of_nonneg_left r b) _,?_⟩,a M m⟩
  exact (mul_le_mul (le_abs_self _) r (div_nonneg (Forest.count_pos _).le (pow_pos f 3).le)
      (abs_nonneg _)).trans h

theorem exact_size (g : ∀ i, ((M i).val:ℝ) = z*F) : WindowSize z (z^3) F M := by
  refine ⟨fun i => (g i).ge,?_⟩
  rw [count_formula,g,g,g]
  exact le_of_eq (by ring)

#print axioms PureLadders.stops
#print axioms exact_size

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
