import LoopMarkedExact

/-!
# The full deletion logarithm with an anchored external Taylor bound

The incidence estimate needs the whole deleted log at the auxiliary slot.
Allocation by the number of covered sites would not compute this quantity.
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

def gapLog (v : α → ℂ) (y : J → ℂ) :=
  Complex.log (actual V P volume univ (TaylorLog.decorate a y v) /
    actual V P volume (univ.erase x) (TaylorLog.decorate a y v))

def delta (v w : α → ℂ) (m : α →₀ ℕ) :=
  (Occurrence.power v m - Occurrence.power w m) * coeff V P volume univ x m

include r sl
theorem gap_expansion (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (y : J → ℂ) (hy : ∀ j, ‖y j‖ ≤ 1) :
    HasSum (fun m => Occurrence.power y (Background.total a m) * delta V P x v w m)
      (gapLog V P x a v y - gapLog V P x a w y) := by
  have bound (u : α → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
      ∀ i, ‖TaylorLog.decorate a y u i‖ ≤ 1 := fun i =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character y hy).le _) (norm_nonneg _) (hu i))
  have f := (coefficients V P volume Slice.triple_dim r sl (mem_univ x)).2.2
  refine ((f _ (bound v hv)).2.2.sub (f _ (bound w hw)).2.2).congr_fun ?_
  intro m
  have key (z : α → ℂ) : Occurrence.power (TaylorLog.decorate a y z) m =
      Occurrence.power y (Background.total a m) * Occurrence.power z m :=
    Background.evaluate a y hy z m
  simp only [delta,key]
  ring

omit [Finite Y] in
theorem gap_term (hσ : 0 ≤ σ) (g : Geometry V.S p L x v w D 0)
    (c : Change v w D σ ε) (m : α →₀ ℕ) :
    ‖delta V P x v w m‖ * Real.exp (σ * spread p L x m)
      ≤ ε * ‖coeff V P volume univ x m‖ := by
  by_cases ne : Occurrence.power v m = Occurrence.power w m
  · simp only [delta,ne,sub_self,zero_mul,norm_zero]
    exact mul_nonneg c.nn (norm_nonneg _)
  by_cases nz : coeff V P volume univ x m = 0
  · simp [delta,nz]
  have z := reach V P volume Slice.triple_dim r sl x (mem_univ x) g m ne nz
  rw [delta,norm_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left z.1 hσ)) (norm_nonneg _)).trans
    (RootError.product c m ne)) (norm_nonneg _)

theorem gap_price (hσ : 0 ≤ σ) (g : Geometry V.S p L x v w D 0)
    (c : Change v w D σ ε) (inc : ∀ i, ∀ j ∈ (a i).support, q j ∈ L i) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ),
      SpatialCost.cost (anchor q hσ (p x)) T ≤ ε * (P.t / P.u)^2 ∧
      ∀ y : J → ℂ, ∀ hy : ∀ j, ‖y j‖ ≤ 1, Evaluation.test (character y hy) T =
        gapLog V P x a v y - gapLog V P x a w y := by
  obtain ⟨s,b,_⟩ := coefficients V P volume Slice.triple_dim r sl (mem_univ x)
  have t := gap_term V P x r sl hσ g c
  have big := s.mul_left ε
  have small := Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    t big
  have k := small.tsum_le_tsum t big
  rw [tsum_mul_left] at k
  obtain ⟨T,h,y⟩ := Background.group a inc p x hσ (delta V P x v w) small.hasSum
  refine ⟨T,h.trans (k.trans (mul_le_mul_of_nonneg_left b c.nn)),?_⟩
  obtain ⟨hv,hw⟩ := disk c hσ g.nn
  exact fun u hu => (y u hu).unique (gap_expansion V P x a r sl hv hw u hu)

#print axioms gap_expansion
#print axioms gap_term
#print axioms gap_price
end YMCS.Torus.WilsonLoop.Marked
