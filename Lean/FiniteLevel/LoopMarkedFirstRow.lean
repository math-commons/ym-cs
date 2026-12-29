import LoopMarkedRatio
import LoopMarkedFirstOrder

/-!
# Arbitrary-order first correction at bounded evaluations that preserve the lower sectors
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
def afterFirst (n : ℕ) (v w : α → ℂ) (m : α →₀ ℕ) :=
  if n+2 ≤ highOrder V m then delta V P x v w m else 0

include r sl in
theorem gap_next {n : ℕ} (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (y : J → ℂ) (hy : ∀ j, ‖y j‖ ≤ 1)
    (he : High.SameBelow V P (TaylorLog.decorate a y v) (TaylorLog.decorate a y w) volume univ n)
    (ho : High.SameBelow V P (TaylorLog.decorate a y v) (TaylorLog.decorate a y w) volume
      (univ.erase x) (n+1)) (odd : Odd (n+1)) :
    HasSum (fun m => Occurrence.power y (Background.total a m) * afterFirst V P x n v w m)
      (gapLog V P x a v y - gapLog V P x a w y -
       High.integralChange V P (TaylorLog.decorate a y v) (TaylorLog.decorate a y w) volume univ n) := by
  have f (u : α → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) : ∀ i, ‖TaylorLog.decorate a y u i‖ ≤ 1 :=
    fun i => (norm_mul_le _ _).trans
      (mul_le_one₀ ((character y hy).le _) (norm_nonneg _) (hu i))
  refine (High.first_tail V P _ _ (f v hv) (f w hw) volume Slice.triple_dim r univ x
    (mem_univ _) he ho sl odd).congr_fun ?_
  intro m
  have key (z : α → ℂ) : Occurrence.power (TaylorLog.decorate a y z) m =
      Occurrence.power y (Background.total a m) * Occurrence.power z m :=
    Background.evaluate a y hy z m
  simp only [afterFirst,delta,key]
  split <;> ring

variable (s : Spare P) (t : Row V (twice P s))
include t in
theorem first_error {n : ℕ} (odd : Odd (n+1)) (hσ : 0 ≤ σ) (g : Geometry V.S p L x v w D 0)
    (c : Change v w D σ ε) (inc : ∀ i, ∀ j ∈ (a i).support, q j ∈ L i) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ),
      SpatialCost.cost (anchor q hσ (p x)) T ≤ ε * (High.expense P.δ (n+2) * P.t^(n+2)) ∧
      ∀ y : J → ℂ, ∀ hy : ∀ j, ‖y j‖ ≤ 1,
        let Q := twice P s
        let u := TaylorLog.decorate a y v
        let z := TaylorLog.decorate a y w
        High.SameBelow V Q u z volume univ n →
        High.SameBelow V Q u z volume (univ.erase x) (n+1) →
        Evaluation.test (character y hy) T = gapLog V Q x a v y - gapLog V Q x a w y -
          High.integralChange V Q u z volume univ n := by
  let Q := twice P s
  have sl₀ := still_open P s
  obtain ⟨u,_,_⟩ := coefficients V Q volume Slice.triple_dim t sl₀ (mem_univ x)
  let d := fun m => if n+2 ≤ highOrder V m then ‖coeff V Q volume univ x m‖ else 0
  have known : Summable d := by
    refine Summable.of_nonneg_of_le (fun _ => ?_) (fun _ => ?_) u <;>
      unfold d <;> split <;> first | exact le_rfl | exact norm_nonneg _
  have b := High.absolute_tail V P s volume Slice.triple_dim t (mem_univ x) (n+2) (by omega)
  have h (m : α →₀ ℕ) :
      ‖afterFirst V Q x n v w m‖ * Real.exp (σ * spread p L x m) ≤ ε * d m := by
    simp only [d,afterFirst]
    split
    · exact gap_term V Q x t sl₀ hσ g c m
    simp
  have big := known.mul_left ε
  have small := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    h big
  have k := small.tsum_le_tsum h big
  rw [tsum_mul_left] at k
  obtain ⟨T,z,y⟩ := Background.group a inc p x hσ (afterFirst V Q x n v w) small.hasSum
  refine ⟨T,z.trans (k.trans (mul_le_mul_of_nonneg_left b c.nn)),?_⟩
  obtain ⟨hv,hw⟩ := disk c hσ g.nn
  exact fun u hu he ho => (y u hu).unique (gap_next V Q x a t sl₀ hv hw u hu he ho odd)

#print axioms gap_next
#print axioms first_error
end YMCS.Torus.WilsonLoop.Marked
