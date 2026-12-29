import CutPurity

/-!
# Three integrated cut estimates and the one-state clover theory
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


open Torus.ObservationGrid
open YMCS.Marked
variable {l : ℕ} {S R a b c : ℝ} {H : Period → ℝ}

/-- The three error budgets may be chosen unequally. -/
structure ThreeCuts (l : ℕ) (S R a b c : ℝ) : Prop where
  square : PureShape l S R 1 1 a
  rectangle : PureShape l S R 1 2 b
  large : PureShape l S R 2 2 c
  small : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1
  budget : 399/400 ≤ (1-a)^4 * (1-b)^2 * (1-c)

theorem ThreeCuts.ratio (e : ThreeCuts l S R a b c) (h : Candidate 1 l H)
    (j : 0 < S) (q : 0 < R) (z : ℝ) : 399/400 ≤ doubleRatio (box (slide H z) R) := by
  have k : Trace (box H R) := by
    have p := actual_trace one_pos h q 0
    rwa [show slide H 0 = H by funext L; simp [slide]] at p
  have d : (0:ℝ) < 2 := by norm_num
  have a₁ := e.square.lower h j q one_pos one_pos
  have b₁ := e.rectangle.lower h j q one_pos d
  have c₁ := e.large.lower h j q d d
  obtain ⟨u,v,w⟩ := e.small
  rw [shift_box,double_shift,three_identity k]
  exact e.budget.trans (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr u) a₁ 4)
      (pow_le_pow_left₀ (sub_nonneg.mpr v) b₁ 2) (sq_nonneg _)
      (by unfold purity;positivity)) c₁ (sub_nonneg.mpr w) (by unfold purity;positivity))

theorem ThreeCuts.scalar (e : ThreeCuts l S R a b c) (j : 0 < S) (q : 0 < R) :
    ThermalBound.Scalar l 1 := by
  obtain ⟨H,h,_⟩ := Descent.common_profile (l:ℤ) one_pos
  let z := -(H (ObservationGrid.refPeriod 1)/1^3)
  exact ThermalBound.scalar_of_rank h q (double_result (actual_trace one_pos h q z) (e.ratio h j q z))

theorem ThreeCuts.construct (e : ThreeCuts l S R a b c) (j : 0 < S) (q : 0 < R) :
    InfiniteBox.Constructed l ∧ Padding.Spectral l ∧ Padding.Clean l := by
  have h := e.scalar j q
  exact ⟨InfiniteBox.construct h,Padding.spectral h,Padding.clean h⟩

theorem equal_cost (u : PureShape l S R 1 1 (1/2800))
    (v : PureShape l S R 1 2 (1/2800)) (w : PureShape l S R 2 2 (1/2800)) :
    ThreeCuts l S R (1/2800) (1/2800) (1/2800) :=
  ⟨u,v,w,by norm_num,by norm_num⟩

#print axioms ThreeCuts.ratio
#print axioms ThreeCuts.scalar
#print axioms ThreeCuts.construct
#print axioms equal_cost

end YMCS.Five.Exterior.Slab.Integrated
