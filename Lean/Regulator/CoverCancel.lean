import CoverCounts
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
variable {Q : ℕ → (ℕ → Level) → Prop} {x : ℕ → ℝ} {m : ℕ+}
  {j i N : ℕ} {γ B C E K μ : ℝ}
variable {G H : Shape} {w T : ℝ}

lemma common_degree (r : Rect H G) (e : count G = 2*count H) (M : Shape) :
    ((r.trans (Rect.second M G)).degree:ℝ) ≤ 2*count M := by
  apply le_of_mul_le_mul_left _ (Forest.count_pos H)
  rw [← (r.trans (Rect.second M G)).size]
  refine (Rect.count_common _ _).trans_eq ?_
  rw [e]
  ring

lemma rect_scale (s : Rect M G) : count M/count G = 1/(s.degree:ℝ) := by
  rw [s.size]
  have := Forest.count_pos M
  have := s.real_pos
  field_simp

lemma cancel_three {K x d h y : ℝ} {k₁ k₂ k₃ : ℝ} (p : 0 ≤ w)
    (a : k₁ = w*k₂) (b : k₂ = 2*k₃)
    (s : |x-k₁*y| ≤ K) (t : |d-k₂*y| ≤ K) (u : |h-k₃*y| ≤ K) :
    |remainder w x d h| ≤ (1+22*w)*K := by
  have z : remainder w x d h = (x-k₁*y) + w*(14*(h-k₃*y) - 8*(d-k₂*y)) := by
    rw [a,b,remainder]
    ring
  rw [z]
  obtain ⟨l₁,r₁⟩ := abs_le.mp s
  obtain ⟨l₂,r₂⟩ := abs_le.mp t
  obtain ⟨l₃,r₃⟩ := abs_le.mp u
  apply abs_le.mpr
  constructor <;> linarith only [l₁,r₁,mul_le_mul_of_nonneg_left l₂ p,
    mul_le_mul_of_nonneg_left r₂ p,mul_le_mul_of_nonneg_left l₃ p,mul_le_mul_of_nonneg_left r₃ p]

/-- Only one projection at a time, with a polynomial ceiling on the
degree. No return or survival test is requested on the upper torus. -/
def PeriodCost (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (a V F K : ℝ) :=
  ∀ {M N} (s : Rect M N), WindowSize a V F M →
    (s.degree:ℝ) ≤ V*F^3 → ∀ n x y,
      Observed p Q M F n x → Observed p Q N F n y →
      |x-count M/count N*y| ≤ K

def ScalarCover (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) :=
  ∀ a V : ℝ, 0 < a → 0 < V → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ F : ℝ in atTop, PeriodCost p Q a V F K

theorem PeriodCost.common {x d h : ℝ} (s : PeriodCost p Q a (2*V) F K)
    (r : Along p Q) (f : p.B ≤ F)
    (g : Rect H G) (ratio : count G = 2*count H)
    (size : count G ≤ count M) (vol : count M ≤ V*F^3)
    (m₀ : WindowSize a (2*V) F M) (g₀ : WindowSize a (2*V) F G) (h₀ : WindowSize a (2*V) F H)
    (obs : Observed p Q M F n x) (cube : Observed p Q G F n d)
    (half : Observed p Q H F n h) :
    |remainder (count M/count G) x d h| ≤ (1+22*(count M/count G))*K := by
  obtain ⟨z,t⟩ := r.upper f n (Rect.common M G)
  have y : Observed p Q (Rect.common M G) F n (z n) := ⟨z,t.end_point,rfl⟩
  have b := (Rect.first_degree M G).trans (size.trans m₀.2)
  have c := (Rect.second_degree M G).trans m₀.2
  have u := (common_degree g ratio M).trans
    (show 2*count M ≤ 2*V*F^3 by linarith only [vol])
  have p₀ := (div_pos (Forest.count_pos M) (Forest.count_pos G)).le
  apply cancel_three p₀ _ _ (s _ m₀ b n _ _ obs y) (s _ g₀ c n _ _ cube y)
    (s _ h₀ u n _ _ half y)
  · rw [div_mul_div_cancel₀ (Forest.count_pos G).ne']
  · rw [ratio,mul_div_assoc]

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
