import SerialCost
/-!
# All charts through a prescribed finite segment on the same tracked history
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

def Fine (X : ℕ → Record) (j : ℕ) (ε δ : ℝ) :=
  ∀ i, i < j → fluct (X (i+1)) ≤ min ε δ

def Stage (P : Plan l 1) (g : 0 < α) (j : ℕ) (U : Bounds) (B : Book) :=
  ∀ k : ℕ, 1 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    ∀ {a h s δ p w r t J ρ : ℝ} {d : ℕ} {X : ℕ → Record} (ht : 0 < t),
    0 < h → 0 < d → h ≤ ρ → Within U t J ρ δ →
    Starts k (X 0) → Tracked P a h s δ p w r d j X → Fine X j ε δ →
      At P g B h k j (X j) ∧ ∀ i, i ≤ j → Priced P ht J ρ h k i (X i)

theorem stage (hl : 2 ≤ l.val) (f : Infrastructure l g) (P : Plan l 1) (j : ℕ) :
    ∃ U B, Stage P g j U B := by
  induction j with
  | zero =>
    obtain ⟨B,init⟩ := start P g
    refine ⟨bounds P B 1 one_pos,B,fun k _ => ⟨1,one_pos,?_⟩⟩
    intro a h s δ p w r t J ρ d X ht ph _ sub v orig _ _
    have base := init (h := h) orig
    refine ⟨base,fun i e => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero e
    exact base.read (ph.trans_le sub) sub v.fits
  | succ j ih =>
    obtain ⟨U,B,paid⟩ := ih
    obtain ⟨B',cap,hc,step⟩ := transit hl f P B
    refine ⟨U.merge (bounds P B' cap hc),B',fun k hk => ?_⟩
    obtain ⟨u,pu,old⟩ := paid k hk
    obtain ⟨v,pv,push⟩ := step k hk
    refine ⟨min u v,lt_min pu pv,?_⟩
    intro a h s δ p w r t J ρ d X ht ph dd sub bound init log fine
    obtain ⟨prev,rows⟩ := old ht ph dd sub bound.left init
      (fun i hi => log i (by omega)) (fun i hi =>
        (fine i (by omega)).trans (min_le_min (min_le_left _ _) le_rfl))
    obtain ⟨b,u₀,v₀⟩ := log j (by omega)
    have clip := fine j (by omega)
    rw [u₀] at prev
    rw [v₀] at clip
    have sz := le_min_iff.mp clip
    have done := push b ph dd bound.right.cap (le_min_iff.mp sz.1).2 sz.2 prev
    rw [← v₀] at done
    refine ⟨done,fun i hi => ?_⟩
    rcases hi.eq_or_lt with eq|lt
    · subst i
      exact done.read (ph.trans_le sub) sub bound.right.fits
    exact rows i (by omega)

#print axioms stage

end Serial

end YMCS.Level.PureGuard
