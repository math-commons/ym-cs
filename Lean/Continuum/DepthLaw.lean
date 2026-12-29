import DepthInner
import CoreRead
import CoreValue
import CoreChoice
import QuotientSeries
import LiftUnit

/-! The two sums in the terminal density are the actual rows of
the classical prefix and the rule ledger on the same grid. -/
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

theorem ledger_rows {z : ℕ → Level} {v : Ledger z} {J : Laws (z n).grid}
    (zq : p.dataAt γ D n z) (bal : v.Balanced p.s₂ p.t p.L p.T n)
    (run : Recorded p.t p.c p.b k v n (z n) J)
    (gate : Gate p.t) (g : 0 < n) :
    DescribesAt p D (z n).coupling J ⟨∑ i, (z n).rows i,∑ i, v.rows n .signed i⟩ := by
  obtain ⟨y,e,u⟩ := run
  have eq : y = v.rows n := eq_of_heq (Sigma.mk.inj e).2
  subst y
  have s := zq.classicalCost n le_rfl g
  have f := (bal.1 n le_rfl .signed).1.1
  obtain ⟨_,h,t⟩ := u .signed
  refine ⟨
    sum_paid _ s,sum_paid _ (fun i => (boundNorm _ _).trans (f i)),_,h,?_⟩
  intro w b
  have l : ‖w‖ ≤ 1 := b.trans
    ((p.room.strict.le.trans p.room.stays).trans (p.ad.trans p.hd).le)
  have l₁ := gate.inside l
  have m := t w b
  simp only [Forest.component,leftLevel,rightLevel,detPair,det_zero,mul_one,
    candidate,if_neg g.ne',actionAt,← gate.reads (unit_box l),inverse_coords,
    divide_field p.pos,sum_total _ (unit_box (l₁.trans l)),sum_value _ (unit_box l)] at m
  rw [← gate.reads (unit_box l)]
  exact m


inductive Produced (p : Setup l τ k) (γ D P : ℝ) (H₀ n : ℕ) :
    (M : Shape) → ℝ → Laws M → CoreRows M → Prop where
  | last {z : ℕ → Level} {v : Ledger z} {J : Laws (z n).grid}
      (q : p.dataAt γ D n z) (bal : v.Balanced p.s₂ p.t p.L p.T n)
      (tr : Trace p.s₁ p.s₂ p.R p.K p.t τ p.L p.T p.C₂ k (fun _ => p.ε) n H₀ v)
      (rates : ∀ i ≤ n, (z i).coupling = (z n).coupling*l.val^(n-i))
      (stage : ∀ i ≤ n, Inputs.Stage l τ i (z i).grid (z i).coupling (z i).cov (z i).action ∧
        Describes p.t (z i).coupling (z i).action (z i).rows ∧ ∀ j, ‖tail (z i).rows j‖ ≤ P)
      (tag : Recorded p.t p.c p.b k v n (z n) J)
      (read : ReadAt p γ D (z n).grid (z n).coupling n J) :
      Produced p γ D P H₀ n (z n).grid (z n).coupling J
        ⟨∑ i, (z n).rows i,∑ i, v.rows n .signed i⟩

lemma produce (ready : TrialEquipped p γ D P H₀) (f : p.B ≤ F) (n : ℕ) (M : Shape) :
    ∃ J X, Produced p γ D P H₀ n M F J X := by
  obtain ⟨z,W,e,g,rates,stage,_,⟨v,_,bal,_,_,tr,_,all⟩,q,_⟩ := ready n M F f
  subst M F
  obtain ⟨I,J,T,plan,_⟩ := all n le_rfl
  exact ⟨J,_,.last q bal tr rates stage plan.run.tested
    ⟨_,path_of_prefix q bal le_rfl plan⟩⟩

lemma Produced.read (u : Produced p γ D P H₀ n M F J X) : ReadAt p γ D M F n J := by
  cases u with
  | last _ _ _ _ _ _ w => exact w

lemma Produced.rows (u : Produced p γ D P H₀ n M F J X) (g : Gate p.t) (a : 0 < n) :
    DescribesAt p D F J X := by
  cases u with
  | last q bal _ _ _ tag _ => exact ledger_rows q bal tag g a

lemma Produced.action (u : Produced p γ D P H₀ n M F J X) :
    ∃ (x : HistoryAt l τ M) (G : Dens M), x.n = n ∧ x.β = F ∧ Describes p.t x.β x.F G ∧
      (∀ j, ‖tail G j‖ ≤ P) ∧ X.classical = ∑ i, G i := by
  cases u with
  | last _ _ _ _ stage _ _ =>
    obtain ⟨a,b,c⟩ := stage n le_rfl
    exact ⟨⟨_,_,_,_,a⟩,_,rfl,rfl,b,c,rfl⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
