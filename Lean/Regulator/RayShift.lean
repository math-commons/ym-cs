import RayInputs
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

open ShortTrace (Settles Below adjusted traceAt normalized)
variable {H₀ : ℝ → ℝ} {v r : ℕ}

lemma FitsAt.window (x : FitsAt l B V h M) (u : Tendsto s L (𝓝 B)) (q : 0 < B) :
    ∀ᶠ i in L, WindowSize (roomAt l B h) V (zoom l s h i) M := by
  have t : Tendsto (zoom l s h) L (𝓝 (B*l.val^h)) := u.mul_const _
  have z := (t.pow 3).const_mul V
  have e : 0 < B*l.val^h := by positivity
  filter_upwards [z.eventually (lt_mem_nhds x),
    t.eventually (gt_mem_nhds (show B*l.val^h < 2*(B*l.val^h) by linarith))]
    with i g b
  refine ⟨?_,g.le⟩
  intro j
  refine le_trans ?_ (show (1:ℝ) ≤ (M j).val by exact_mod_cast (M j).pos)
  rw [roomAt,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact b.le

lemma FitsAt.finer (x : FitsAt l B V h M) (j : ℕ) :
    FitsAt l B V (h+j) (inputGrid l j M) := by
  unfold FitsAt at *
  rw [input_count,pow_add,← mul_assoc B,mul_pow (B*_)]
  refine (mul_lt_mul_of_pos_left x (by positivity : 0 < ((l.val:ℝ)^j)^3)).trans_eq ?_
  ring

def priceOn (K : ℤ) (β : ℝ) (M : Shape) := log (Z M β K).re / count M

def actualAt (l : ℕ+) (s : ι → ℝ) (k : ℤ) (depth : ι → ℕ) (h : ℕ) (M : Shape) :=
  fun i => priceOn k (initial l s depth i) (inputGrid l (depth i-h) M)

lemma join (l : ℕ+) (M : Shape) (e : h+j ≤ n) :
    inputGrid l (n-(h+j)) (inputGrid l j M) = inputGrid l (n-h) M := by
  rw [inputGrid,inputGrid,inputGrid,← Function.iterate_add_apply,
    show n-(h+j)+j=n-h by omega]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
