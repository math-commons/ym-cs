import DepthPrice

/-! One signed question on the ledger, on a fixed output torus.
The lower cutoff is chosen before the output torus. -/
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

def SignedTest (p : Setup l τ k) (γ D P : ℝ) (H₀ : ℕ) :=
  ∃ B₀ : ℝ, ∀ B : ℝ, ∀ M : Shape, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
    ∀ F, B₀ ≤ F → p.B ≤ F → F ≤ B → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
      ∀ {J J' X X'}, Produced p γ D P H₀ n M F J X → Produced p γ D P H₀ n' M F J' X' →
      ∀ u, ‖oscillation p X'.quantum u - oscillation p X.quantum u‖ ≤ ε

structure Tracing (p : Setup l τ k) (γ D P : ℝ) (H₀ : ℕ) : Prop where
  gate : Gate p.t
  budget : ∃ K μ, FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ
  ready : TrialEquipped p γ D P H₀
  limits : ∀ n, FormLimit l τ n ∧ PathLimit l τ n

lemma Tracing.cap (g : Tracing p γ D P H₀) (v : SignedTest p γ D P H₀) :
    ∃ B₀ : ℝ, ∀ B : ℝ, ∀ M : Shape, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ,
      ∀ F, B₀ ≤ F → F ≤ B → ∀ n n' : ℕ, d ≤ n → d ≤ n' →
        ∃ J J' : Laws M, ReadAt p γ D M F n J ∧ ReadAt p γ D M F n' J' ∧
          ∀ u, ‖perLog p J' u - perLog p J u‖ ≤ ε := by
  obtain ⟨k,μ,w⟩ := g.budget
  obtain ⟨B₀,h⟩ := v
  refine ⟨max B₀ p.B,?_⟩
  intro B M ε e
  have sq := classical_cube g.gate.pos (fun n => (g.limits n).1) P M
  have c := Forest.count_pos M
  have i := half_pos (mul_pos c e)
  obtain ⟨a,s⟩ := classical_paid g.gate sq γ D B H₀ i
  obtain ⟨b,t⟩ := h B M _ i
  refine ⟨max 1 (max a b),?_⟩
  intro F f y n n' x z
  obtain ⟨m,q⟩ := max_le_iff.mp f
  obtain ⟨r,d⟩ := max_le_iff.mp x
  obtain ⟨r',d'⟩ := max_le_iff.mp z
  obtain ⟨J,X,l⟩ := produce g.ready q n M
  obtain ⟨J',X',l'⟩ := produce g.ready q n' M
  refine ⟨J,J',l.read,l'.read,fun u => ?_⟩
  have j := s F q y n n' (max_le_iff.mp d).1 (max_le_iff.mp d').1 l l' u
  have j' := t F m q y n n' (max_le_iff.mp d).2 (max_le_iff.mp d').2 l l' u
  rw [← mul_le_mul_iff_right₀ c,show Forest.count M = ‖(Forest.count M : ℂ)‖ by
    rw [Complex.norm_real,Real.norm_of_nonneg c.le],← norm_mul,l.D1 g.gate w r l' r',
    split_cost,split_cost,add_sub_add_comm,Complex.norm_real,Real.norm_of_nonneg c.le]
  exact (norm_add_le ..).trans ((add_le_add j j').trans (add_halves _).le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
