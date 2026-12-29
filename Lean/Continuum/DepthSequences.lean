import DepthJointPull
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
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

structure Sample (p : Setup l τ k) (M : Shape) (D : ℝ) where
  n : ℕ
  F : ℝ
  S : YMCS.AnalyticHistory.Map (fine l M) M
  g : Change l M
  x : YMCS.AnalyticHistory.Family (fine l M)
  physical : Physical p n M F S g
  fee : Live p D x
  above : p.B ≤ F

variable {u v : ℕ → Sample p M D}

lemma Sample.pos (z : Sample p M D) : 0 < z.F := zero_lt_one.trans_le (p.large.trans z.above)

abbrev ResultAt (p : Setup l τ k) (M : Shape) (D : ℝ) :=
  Sample p M D → YMCS.AnalyticHistory.Family M

def catches (H : ResultAt p M D) (B ε : ℝ) :=
  ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ ∀ u v : Sample p M D, d ≤ u.n → d ≤ v.n →
    u.F = v.F → u.F ≤ B → MatchAt p δ u.x v.x → MatchAt p ε (H u) (H v)

def sharedInputs (u v : ℕ → Sample p M D) :=
  ∀ n, Below n (fun i => readTotal (u i).x) (fun i => readTotal (v i).x)

lemma uniform_of_shared {H : ResultAt p M D} {ε : ℝ}
    (s : ∀ u v : ℕ → Sample p M D, Tendsto (fun i => (u i).n) atTop atTop →
      Tendsto (fun i => (v i).n) atTop atTop →
      (∀ i, (u i).F = (v i).F) → (∀ i, (u i).F ≤ B) → sharedInputs u v →
      ∃ i, MatchAt p ε (H (u i)) (H (v i))) :
    catches H B ε := by
  by_contra q
  unfold catches at q
  push Not at q
  choose a b da db eq ub close bad using fun i : ℕ =>
    q (1/((i:ℝ)+1)) i (by positivity)
  have r (z : Vars (fine l M)) (e : ‖z‖ ≤ p.c) :
      Tendsto (fun i => readTotal (a i).x z - readTotal (b i).x z) atTop (𝓝 0) := by
    have hu := unit_box (e.trans (smaller p).le)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_zero_right,read_eq _ hu,read_eq _ hu]
    exact close i ⟨z,e⟩
  obtain ⟨φ,m,k⟩ := coalesce p.room.live (smaller p)
    (fun i => (a i).fee.paid) (fun i => (b i).fee.paid) r
  obtain ⟨i,y⟩ := s (a ∘ φ) (b ∘ φ) ((tendsto_atTop_mono da tendsto_id).comp m.tendsto_atTop)
    ((tendsto_atTop_mono db tendsto_id).comp m.tendsto_atTop)
    (fun j => eq (φ j)) (fun j => ub (φ j)) k
  exact bad (φ i) y

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
