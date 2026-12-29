import WilsonSingular
import PeriodDistance
import RootCount
import KernelInverse

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount Real

def site (a : State N) := locate a.1

lemma step_len (x : Site N) (i : Axis) :
    dist (locate x) (locate (step x i)) ≤ 1 := by
  rw [dist_comm]
  exact (actualGrid N).hop x i

lemma offset_inj (o : Site N) : Function.Injective (offset o) := by
  intro x y h
  have e := finish o x
  unfold second first at e
  rw [h] at e
  exact e.symm.trans (finish o y)

lemma site_shell {μ : ℝ} (h : 0 < μ) (a : State N) :
    ∑ b, exp (-μ * dist (site a) (site b)) ≤ price 4 μ 0 := by
  let f : Color × Spin ≃ Fin 4 := Fintype.equivFinOfCardEq (by
    simp [Color,Spin])
  refine shells h (fun b => dist (site a) (site b))
    (fun b => (f b.2,offset a.1 b.1)) ?_ ?_
  · intro b c e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact Prod.ext (offset_inj _ q) (f.injective p)
  · intro b i
    rw [add_zero,dist_comm]
    exact (actualGrid N).axis a.1 b.1 i

lemma price_pos {μ : ℝ} (h : 0 < μ) : 0 < price 4 μ 0 := by
  have p : 0 < 1 - exp (-μ/3) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold price
  positivity

def FiniteRange (A : Kernel N) (d : ℝ) : Prop :=
  ∀ a b, d < dist (site a) (site b) → A a b = 0

lemma row {A : Kernel N} {d s : ℝ} (range : FiniteRange A d) (bound : ‖A‖ ≤ 1)
    (hs : 0 ≤ s) (a : State N) :
    ∑ b, exp (s * dist (site a) (site b)) * ‖A a b‖ ≤ exp ((s+1)*d) * price 4 1 0 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_shell (by norm_num : (0:ℝ)<1) a)
    (exp_pos ((s+1)*d)).le)
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  by_cases h : d < dist (site a) (site b)
  · rw [range a b h,norm_zero,mul_zero]
    positivity
  · refine le_trans (mul_le_of_le_one_right (exp_pos _).le
      ((SpectralRows.entryBound _ _ _).trans bound)) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [not_lt.mp h])

lemma range_star {A : Kernel N} {d : ℝ} (h : FiniteRange A d) : FiniteRange Aᴴ d := by
  intro a b e
  rw [conjTranspose_apply,h b a (by rwa [dist_comm]),star_zero]

lemma range_mul {A B : Kernel N} {d e : ℝ} (h : FiniteRange A d) (k : FiniteRange B e) :
    FiniteRange (A*B) (d+e) := by
  intro a b t
  rw [mul_apply]
  refine sum_eq_zero fun c _ => ?_
  by_cases u : d < dist (site a) (site c)
  · rw [h a c u,zero_mul]
  · rw [k c b (by linarith [dist_triangle (site a) (site c) (site b)]),mul_zero]

lemma range_dirac (U : Field N) : FiniteRange (dirac U) 1 := by
  intro a b h
  have n : a ≠ b := by rintro rfl; norm_num at h
  have p (i : Axis) : step a.1 i ≠ b.1 := by
    intro e
    have u := step_len a.1 i
    rw [e] at u
    exact h.not_ge u
  have q (i : Axis) : step b.1 i ≠ a.1 := by
    intro e
    have u := step_len b.1 i
    rw [e,dist_comm] at u
    exact h.not_ge u
  simp [dirac,n,hop,shift,p,q]


end
end YMCS.Torus.WilsonFree
