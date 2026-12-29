import CutLimit

/-!
# A one-state criterion using only positive decompositions of actual transfer powers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Torus.ObservationGrid Strip.Cutoff LimitRank
open YMCS.Marked
variable {α w : ℕ → ℝ} {g R x y c : ℝ} {k : ℤ} {l r : ℕ} {P : Period → ℝ}
  {X : ℕ → ℝ} {T : Tower α w g k R x y}

def ThreeActual (α w : ℕ → ℝ) (l : ℕ) (R : ℝ) :=
  OnShape α w 1 l R 1 1 (1/2800) ∧
  OnShape α w 1 l R 1 2 (1/2800) ∧
  OnShape α w 1 l R 2 2 (1/2800)

lemma trace_unshifted (h : Candidate g k P) (o : 0 < g) (q : 0 < R) : Trace (box P R) := by
  have p := actual_trace o h q 0
  rwa [show slide P 0 = P by funext L; simp [slide]] at p

theorem ThreeActual.scalar (v : ThreeActual α w l R) (h : Candidate 1 l P)
    (a : Profile α w 1 l P) (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < R) : ThermalBound.Scalar l 1 := by
  have f := trace_unshifted h one_pos q
  have d : (0:ℝ) < 2 := by norm_num
  have t := v.1.lower a j e q one_pos one_pos f
  have u := v.2.1.lower a j e q one_pos d f
  have s := v.2.2.lower a j e q d d f
  let z := -(P (ObservationGrid.refPeriod 1)/1^3)
  refine ThermalBound.scalar_of_rank h q (double_result (actual_trace one_pos h q z) ?_)
  rw [relative,shift_box,double_shift,three_identity f]
  have b : (0:ℝ) ≤ 1-1/2800 := by norm_num
  refine le_trans ?_ (mul_le_mul (mul_le_mul (pow_le_pow_left₀ b t 4)
    (pow_le_pow_left₀ b u 2) (sq_nonneg _) (by unfold purity;positivity)) s b
    (by unfold purity;positivity))
  norm_num

theorem actual_three (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R x y : ℝ, Nonempty (Tower α (truePrice α 1 l) 1 l R x y)) ∧
      ∀ R : ℝ, 0 < R → ThreeActual α (truePrice α 1 l) l R →
      InfiniteBox.Constructed l ∧ Padding.Spectral l ∧ Padding.Clean l := by
  obtain ⟨P,α,h,_,j,e,a,t,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,e,t,fun _ q v => ?_⟩
  have b := v.scalar h a j e q
  exact ⟨InfiniteBox.construct b,Padding.spectral b,Padding.clean b⟩

#print axioms trace_unshifted
#print axioms ThreeActual.scalar
#print axioms actual_three

end YMCS.Five.Exterior.Slab.Integrated
