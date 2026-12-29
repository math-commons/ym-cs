import UnitScale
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {g : ℕ → ℂ} {r : ℝ}

theorem tail_control (p : 0 ≤ r) (q : r < 1) (n : ℕ) (h : ∀ j, n ≤ j → ‖g j‖ ≤ r^j) :
    Summable (fun i => g (i+n)) ∧
    ‖∑' i, g (i+n)‖ ≤ r^n * (1-r)⁻¹ := by
  have u := (summable_geometric_of_lt_one p q).mul_left (r^n)
  have b (i : ℕ) : ‖g (i+n)‖ ≤ r^n * r^i := by
    rw [← pow_add,add_comm]
    exact h _ (by omega)
  rw [← tsum_geometric_of_lt_one p q,← tsum_mul_left]
  exact ⟨u.of_norm_bounded b,tsum_of_norm_bounded u.hasSum b⟩

theorem tail_correct (X : ℕ → ℂ) (r : ℝ) (p : 0 ≤ r) (q : r < 1) (m : ℕ)
    (h : ∀ n, m ≤ n → Adjacent (r^n) (X (n+1)) (X n)) :
    ∃ z : ℂ, ∀ n, m ≤ n → Adjacent (r^n*(1-r)⁻¹) (X n) z := by
  have a (n : ℕ) : ∃ v : ℂ, m ≤ n → ‖v‖ ≤ r^n ∧ X (n+1) = X n * Complex.exp v := by
    by_cases e : m ≤ n
    · obtain ⟨v,y⟩ := h n e
      exact ⟨v,fun _ => y⟩
    exact ⟨0,fun u => (e u).elim⟩
  choose w u using a
  let d (n : ℕ) := ∑' i, w (i+n)
  have c (n : ℕ) (t : m ≤ n) : Summable (fun i => w (i+n)) ∧ ‖d n‖ ≤ r^n*(1-r)⁻¹ :=
    tail_control p q n (fun _ y => (u _ (t.trans y)).1)
  have j (n : ℕ) (t : m ≤ n) : d n = w n + d (n+1) := by
    unfold d
    rw [(c n t).1.tsum_eq_zero_add]
    simp only [zero_add,add_assoc,add_comm 1]
  refine ⟨X m * Complex.exp (d m),fun n e => Adjacent.rev ⟨d n,(c n e).2,?_⟩⟩
  induction n, e using Nat.le_induction with
  | base => rfl
  | succ n v ih => rw [ih,j n v,(u n v).2,Complex.exp_add,mul_assoc]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
