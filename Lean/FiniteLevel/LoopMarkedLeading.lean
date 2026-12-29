import LoopMarkedRatio
import LoopMarkedResidual

/-!
# Fourth-order correction to the anchored ratio with all external powers retained
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.AbsoluteSeries YMCS.LocalRoot YMCS.RootError
variable {ι α J Y : Type} [LinearOrder ι] [Fintype ι]
    [Countable α] [PseudoMetricSpace Y] [Finite Y]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (x : ι) (a : α → J →₀ ℕ)
    {σ ε : ℝ} {D : α → ℝ} {v w : α → ℂ}
    {p : ι → Y} {q : J → Y} {L : α → Finset Y}
    (r : Row V P) (sl : P.t < P.u)



open YMCS.Curvature.Jet
def afterTwo (v w : α → ℂ) (m : α →₀ ℕ) :=
  if 4 ≤ highOrder V m then delta V P x v w m else 0

def lead (v : α → ℂ) (y : J → ℂ) := High.low V P (TaylorLog.decorate a y v) volume univ x

def beyond (v : α → ℂ) (y : J → ℂ) := gapLog V P x a v y - lead V P x a v y

include r sl in
theorem gap_after (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (y : J → ℂ) (hy : ∀ j, ‖y j‖ ≤ 1) :
    HasSum (fun m => Occurrence.power y (Background.total a m) * afterTwo V P x v w m)
      (beyond V P x a v y - beyond V P x a w y) := by
  have f (u : α → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :=
    High.high_four V P (TaylorLog.decorate a y u)
      (fun i => (norm_mul_le _ _).trans
        (mul_le_one₀ ((character y hy).le _) (norm_nonneg _) (hu i)))
      volume Slice.triple_dim r (mem_univ x) sl
  refine ((f _ hv).sub (f _ hw)).congr_fun ?_
  intro m
  have key (z : α → ℂ) : Occurrence.power (TaylorLog.decorate a y z) m =
      Occurrence.power y (Background.total a m) * Occurrence.power z m :=
    Background.evaluate a y hy z m
  simp only [afterTwo,delta,key]
  split <;> ring

variable (s : Spare P) (t : Row V (twice P s))
include t in
theorem gap_error (hσ : 0 ≤ σ) (g : Geometry V.S p L x v w D 0)
    (c : Change v w D σ ε) (inc : ∀ i, ∀ j ∈ (a i).support, q j ∈ L i) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ),
      SpatialCost.cost (anchor q hσ (p x)) T ≤ ε * (High.expense P.δ 4 * P.t^4) ∧
      ∀ y : J → ℂ, ∀ hy : ∀ j, ‖y j‖ ≤ 1, Evaluation.test (character y hy) T =
        beyond V (twice P s) x a v y - beyond V (twice P s) x a w y := by
  let Q := twice P s
  have sl₀ := still_open P s
  obtain ⟨u,_,_⟩ := coefficients V Q volume Slice.triple_dim t sl₀ (mem_univ x)
  let d := fun m => if 4 ≤ highOrder V m then ‖coeff V Q volume univ x m‖ else 0
  have known : Summable d := by
    refine Summable.of_nonneg_of_le (fun _ => ?_) (fun _ => ?_) u <;>
      unfold d <;> split <;> first | exact le_rfl | exact norm_nonneg _
  have b := High.absolute_tail V P s volume Slice.triple_dim t (mem_univ x) 4 (by norm_num)
  have h (m : α →₀ ℕ) :
      ‖afterTwo V Q x v w m‖ * Real.exp (σ * spread p L x m) ≤ ε * d m := by
    simp only [d,afterTwo]
    split
    · exact gap_term V Q x t sl₀ hσ g c m
    simp
  have big := known.mul_left ε
  have small := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    h big
  have k := small.tsum_le_tsum h big
  rw [tsum_mul_left] at k
  obtain ⟨T,z,y⟩ := Background.group a inc p x hσ (afterTwo V Q x v w) small.hasSum
  refine ⟨T,z.trans (k.trans (mul_le_mul_of_nonneg_left b c.nn)),?_⟩
  obtain ⟨hv,hw⟩ := disk c hσ g.nn
  exact fun u hu => (y u hu).unique (gap_after V Q x a t sl₀ hv hw u hu)

#print axioms gap_after
#print axioms gap_error
end YMCS.Torus.WilsonLoop.Marked
