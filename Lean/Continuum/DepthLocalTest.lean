import DepthDiskCost

/-! Consistency on bounded inputs is qualitative. Prices on the
two incoming trials matter, but the emitted rows are compared by
their sums only. -/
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

def MatchAt (p : Setup l τ k) {M : Shape} (δ : ℝ) (x y : YMCS.AnalyticHistory.Family M) :=
  ∀ u : AngleBox M p.c, ‖sumAt x u.val - sumAt y u.val‖ ≤ δ

def PullTest (p : Setup l τ k) :=
  ∀ (M : Shape) (B D ε : ℝ), 0 < D → 0 < ε →
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ ∀ (n m : ℕ), d ≤ n → d ≤ m →
      ∀ (F : ℝ), p.B ≤ F → F ≤ B →
      ∀ {S S' g g'}, Physical p n M F S g → Physical p m M F S' g' →
      ∀ a b, Live p D a → Live p D b → MatchAt p δ a b →
        MatchAt p ε (S.run a) (S'.run b)

def AddTest (p : Setup l τ k) :=
  ∀ (M : Shape) (B ε : ℝ), 0 < ε →
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧ ∀ (n m : ℕ), d ≤ n → d ≤ m →
      ∀ (F : ℝ), p.B ≤ F → F ≤ B →
      ∀ {S S' g g'}, Physical p n M F S g → Physical p m M F S' g' →
      ∀ a b, Live p p.T a → Live p p.T b → MatchAt p δ a b →
        MatchAt p ε (g a).rows (g' b).rows

lemma sum_plus (p : Setup l τ k) (x y : YMCS.AnalyticHistory.Family M) (u : AngleBox M p.c) :
    sumAt (x+y) u.val = sumAt x u.val + sumAt y u.val :=
  DFunLike.congr_fun (cap_add p x y) u

lemma sum_minus (p : Setup l τ k) (x y : YMCS.AnalyticHistory.Family M) (u : AngleBox M p.c) :
    sumAt (x-y) u.val = sumAt x u.val - sumAt y u.val :=
  DFunLike.congr_fun (cap_sub p x y) u

lemma MatchAt.pull (q : MatchAt p ε (S.run (a-u₁)) (S'.run b₁)) :
    nearSum p ε (S.run a) (S'.run b₁) (S.run u₁) := by
  intro u
  have w := q u
  rw [map_sub,sum_minus p,sub_right_comm] at w
  exact w

lemma near_add (q : nearSum p δ a b₁ u₁) (f : δ ≤ ε) :
    MatchAt p ε a (b₁+u₁) := by
  intro u
  rw [sum_plus p,← sub_sub]
  exact (q u).trans f

lemma near_sub (q : nearSum p δ a b₁ u₁) (f : δ ≤ ε) :
    MatchAt p ε (a-u₁) b₁ := by
  intro u
  rw [sum_minus p,sub_right_comm]
  exact (q u).trans f

lemma large_price (h : η*p.T ≥ 64*(p.C₂/F)) (m : 0 ≤ η) (q : p.T ≤ 16*D) :
    2*p.C₂/F + 2*p.C₂/F ≤ η*D := by
  rw [mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left q m]

lemma small_price (h : η*p.T ≥ 64*(p.C₂/F)) (m : 0 ≤ η)
    (d : 0 < D) (q : 16*D < p.T) :
    (2*p.C₂/F)/(p.T/(8*D)-1) ≤ η*D := by
  have z : 2 < p.T/(8*D) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < p.T/(8*D)-1)]
  have k : η*D*(p.T/(8*D)) = η*p.T/8 := by field_simp
  rw [mul_sub,k,mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left q.le m,mul_nonneg m d.le]

lemma high_cutoff (pt : 0 < p.T) (m : 0 < η) :
    ∃ B₀ : ℝ, p.B ≤ B₀ ∧ ∀ F, B₀ ≤ F → η*p.T ≥ 64*(p.C₂/F) := by
  refine ⟨max p.B (64*p.C₂/(η*p.T)),le_max_left _ _,fun F k => ?_⟩
  have g := (le_max_left _ _).trans k
  have z : 0 < F := zero_lt_one.trans_le (p.large.trans g)
  rw [ge_iff_le,← mul_div_assoc,div_le_iff₀ z,mul_comm (η*p.T)]
  exact (div_le_iff₀ (mul_pos m pt)).mp ((le_max_right _ _).trans k)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
