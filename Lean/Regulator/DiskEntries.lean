import MixedBudget
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

lemma unique_conversions {φ : Angular.R → Angular.R} {U : Fields M}
    (a : ConversionAt φ t T) (b : ConversionAt φ t U) : T = U := by
  funext i
  exact germ_ext _ _ (Eventually.of_forall fun u hu => (a u hu i).trans (b u hu i).symm)

include it ds in
lemma test_cost :
    Rows (fineMark M) (fineMark M) hr (J₀*t) T := by
  obtain ⟨U,g,f⟩ := (ds.errors M r hr).1
  rwa [unique_conversions T it f]

include ou ds in
lemma undo_cost :
    Rows (fineMark (fine l M)) (fineMark (fine l M)) hr (J₀*t) U₀ := by
  obtain ⟨U,g,f⟩ := (ds.errors (fine l M) r hr).2
  rwa [unique_conversions U₀ ou f]

lemma enter_limit (M : Shape) (t : ℝ) :
    Tendsto (enter (M := M) t) (𝓝 0) (𝓝 0) := by
  have e := Angular.analytic.continuousAt.tendsto
  rw [Angular.test_zero] at e
  refine tendsto_pi_nhds.mpr fun i => ?_
  have w := e.comp ((tendsto_pi_nhds.mp (small_field (M := M) (t/2))) i.1)
  have v := tendsto_pi_nhds.mp w i.2
  have y := (continuous_apply (A := fun _ : AngleSlot M => ℝ) i).tendsto 0
  have k := (y.add ((v.sub (y.const_mul (t/2))).const_mul (t/2)⁻¹)).const_mul (1/2)
  simpa only [Pi.zero_apply,mul_zero,sub_zero,add_zero] using! k

include it ds er in
lemma front_cost : Rows (rawMark l M) (rawMark l M) hr 1 (front T) :=
  front_bound hr l (test_cost hr T it ds) er

include hr it ds er in
lemma box_front (hu : Box u) : Box (enter t u) :=
  enter_box it u hu (fun j =>
    (row_norm _ _ _ _ (test_cost hr T it ds) j).trans er)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
