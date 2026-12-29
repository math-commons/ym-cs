import MixedAllocation
/-!
# Exponential locality of the mixed rows

We reuse the corresponding upstream constructions with the mixed row
estimate. All supports, coefficients, values and integrals are unchanged.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open RootError
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities
noncomputable section

variable {α : Type*} {v w : α → ℂ} {D : α → ℝ} {τ ε : ℝ}
variable {ι E : Type*} [LinearOrder ι] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) (x : ι)
  {σ ν r : ℝ} (H : Change v w D (σ+ν) ε)

variable [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)

include dim row slack H

theorem estimate {d : (α →₀ ℕ) → ℝ}
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) (nn : ∀ i, 0 ≤ D i) (nd : ∀ m, 0 ≤ d m)
    (measure : ∀ m, power v m ≠ power w m → coeff V P μ univ x m ≠ 0 →
      d m ≤ length D m ∧ r ≤ length D m) :
    let cost := fun m => ‖piece V P μ x v m - piece V P μ x w m‖ * exp (σ*d m)
    Summable cost ∧ (∑' m, cost m) ≤ ε * exp (-(ν*r))*(P.t/P.u)^2 ∧
      ‖part (parts V P μ v) x - part (parts V P μ w) x‖ ≤
        ε * exp (-(ν*r))*(P.t/P.u)^2 := by
  intro cost
  obtain ⟨s,b,_⟩ := coefficients V P μ dim row slack (mem_univ x)
  have bound := piece_bound V P μ x hs hn H measure
  have big := s.mul_left (ε * exp (-(ν*r)))
  have a : Summable cost := Summable.of_nonneg_of_le (fun m =>
    mul_nonneg (norm_nonneg _) (exp_pos _).le) bound big
  have small := a.tsum_le_tsum bound big
  rw [tsum_mul_left] at small
  have upper := small.trans (mul_le_mul_of_nonneg_left b (mul_nonneg H.nn (exp_pos _).le))
  refine ⟨a,upper,le_trans ?_ upper⟩
  obtain ⟨hv,hw⟩ := disk H (add_nonneg hs hn) nn
  have h := (formula V P μ dim row slack v hv x).sub (formula V P μ dim row slack w hw x)
  exact h.norm_le_of_bounded a.hasSum fun m => le_mul_of_one_le_right (norm_nonneg _)
    (one_le_exp (mul_nonneg hs (nd m)))

end

open LocalRoot
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities RootError
noncomputable section

variable {ι α E Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] [PseudoMetricSpace Y] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (x : ι) {v w : α → ℂ} {D : α → ℝ} {σ ν ε r : ℝ}
    {p : ι → Y} {L : α → Finset Y}

include dim row slack

theorem reach {A : Finset ι} (hx : x ∈ A) (G : Geometry V.S p L x v w D r) (m : α →₀ ℕ)
    (ne : power v m ≠ power w m) (nz : coeff V P μ A x m ≠ 0) :
    spread p L x m ≤ length D m ∧ r ≤ length D m := by
  have h {a b : Y} (ha : a ∈ points p L x m) (hb : b ∈ points p L x m) :
      dist a b ≤ length D m := diameter V P μ dim row slack hx G.inc G.nn G.diam nz ha hb
  constructor
  · unfold spread
    apply sup'_le
    intro a ha
    exact h (mem_product.mp ha).1 (mem_product.mp ha).2
  by_contra! bad
  apply ne
  unfold power Finsupp.prod
  apply prod_congr rfl
  intro i hi
  have equal : v i = w i := by
    by_contra n
    rcases G.out i n with far|⟨y,hy,far⟩
    · exact (not_le.mpr bad) (far.trans
        ((single_le_sum (fun j _ => G.nn j) hi).trans (count G.nn m)))
    · have a : y ∈ points p L x m := mem_insert_of_mem (term_sub L hi hy)
      exact (not_le.mpr bad) (far.trans (h a (mem_insert_self _ _)))
  simp only [equal]

theorem bound (G : Geometry V.S p L x v w D r) (H : Change v w D (σ+ν) ε)
    (hs : 0 ≤ σ) (hn : 0 ≤ ν) :
    let cost := fun m => ‖piece V P μ x v m - piece V P μ x w m‖ * exp (σ*spread p L x m)
    Summable cost ∧ (∑' m, cost m) ≤ ε * exp (-(ν*r))*(P.t/P.u)^2 ∧
      ‖part (parts V P μ v) x - part (parts V P μ w) x‖ ≤
        ε * exp (-(ν*r))*(P.t/P.u)^2 :=
  estimate V P μ x H dim row slack hs hn G.nn (positive x) (reach V P μ dim row slack x (mem_univ x) G)


#print axioms estimate
#print axioms reach
#print axioms bound
end
end YMCS.Mixed
