import PackNormalized
/-!
# Pass packing to any entrywise limit and bound the short-strip contribution
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


variable {α : Type} {U : Filter α} {V W : S → S → ℂ} {P C K : ℝ}

def permits (P : ℝ) (V W : S → S → ℂ) :=
  totalDiag W ^ 2 ≤ P * crossCost V W

theorem permits.limit [U.NeBot] {Y Z : α → S → S → ℂ} {q : α → ℝ}
    (h : ∀ᶠ i in U, permits (q i) (Y i) (Z i))
    (a : Tendsto Y U (𝓝 V)) (b : Tendsto Z U (𝓝 W)) (c : Tendsto q U (𝓝 P)) :
    permits P V W := by
  have d := diag_cont.continuousAt.tendsto.comp b
  have e := cost_cont.continuousAt.tendsto.comp (a.prodMk_nhds b)
  exact le_of_tendsto_of_tendsto (d.pow 2) (c.mul e) h

def sumSize (W : S → S → ℂ) := ∑ i, ∑ j, ‖W i j‖

theorem permits.bound (h : permits P V W) (q : 0 ≤ P)
    (a : ∀ i j, ‖V i j‖ ≤ C) : totalDiag W ^ 2 ≤ P * C * sumSize W := by
  unfold permits at h
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ q)
  simp only [crossCost,sumSize,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (a j i) (norm_nonneg _)

lemma spread_mix (W : S → S → ℂ) (d : ℝ) (h : ∀ i, W i i = d) :
    totalDiag W = Fintype.card S * d := by
  simp [totalDiag,h]

def outside (W : S → S → ℂ) :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else ‖W i j‖

lemma split_size (W : S → S → ℂ) (d : ℝ) (p : 0 ≤ d) (h : ∀ i, W i i = d) :
    sumSize W = Fintype.card S * d + outside W := by
  have e (i j : S) : ‖W i j‖ =
      (if i=j then d else 0) + (if i=j then 0 else ‖W i j‖) := by
    by_cases a : i=j
    · subst j
      simp [h,Real.norm_eq_abs,abs_of_nonneg p]
    simp [a]
  unfold sumSize outside
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [e]
  simp [sum_add_distrib]

theorem outside_zero {G : α → S → S → ℂ}
    (h : ∀ i j, i ≠ j → Tendsto (fun x => G x i j) U (𝓝 0)) :
    Tendsto (fun x => outside (G x)) U (𝓝 0) := by
  have c (i j : S) :
      Tendsto (fun x => if i=j then (0:ℝ) else ‖G x i j‖) U (𝓝 0) := by
    by_cases t : i = j
    · simp [t,tendsto_const_nhds]
    simpa [t] using (h i j t).norm
  have y := tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => c i j
  simpa only [outside,sum_const_zero] using y

#print axioms permits.limit
#print axioms permits.bound
#print axioms spread_mix
#print axioms split_size
#print axioms outside_zero
end YMCS.Marked.FiniteLevel.Packing
