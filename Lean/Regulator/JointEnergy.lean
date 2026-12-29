import FirstUniform

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)


lemma links_sub (v a : Angle M) :
    Schur.links (0-a) ≤ 2 * (Schur.links (v-a) + Schur.links v) := by
  unfold Schur.links
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  let z := v x i
  let y := a x i
  change Complex.normSq (0-y) ≤ 2 * (Complex.normSq (z-y) + Complex.normSq z)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im]
  nlinarith [sq_nonneg (2*z.re-y.re),sq_nonneg (2*z.im-y.im)]

lemma tangents_zero (i : Axis) : Vacuum.components (0:Tangent M) i = 0 := by
  funext x j
  simp [Vacuum.components,color]

lemma full_zero :
    (grid l M).full 0 = 0 := by
  have z (x : Site (fine l M)) (p : TreeQuotient.Word Axis) :
      TreeQuotient.path (grid l M).d 0 x p = 0 := by
    induction p generalizing x with
    | nil => rfl
    | cons j p ih => simp [TreeQuotient.path,TreeQuotient.edge,ih]
  funext x i
  simp [TreeQuotient.Grid.full,z]

lemma joint_start (v : Tangent M) :
    joint l M β τ C v 0 = joint l M β τ C 0 0 + β/l.val/τ * angular v := by
  simp only [joint,Schur.block,tangents_zero,full_zero,sub_zero,angular,mul_sum,← sum_add_distrib]
  simp [Schur.links]

include ht in
theorem joint_bound (hist : Schur.History (fine l M) β C)
    (v : Tangent M) (u : Tangent (fine l M)) :
    joint l M β τ C 0 u ≤ 2 * (joint l M β τ C v u + β/l.val/τ * angular v) := by
  obtain ⟨p,k,_⟩ := Schur.history hist
  simp only [joint,Schur.block,tangents_zero,angular,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ Schur.value β C (Vacuum.components u i) := Schur.cost_nonneg k _
  linarith [mul_le_mul_of_nonneg_left (links_sub (Vacuum.components v i)
    ((grid l M).full (Vacuum.components u i))) (by positivity : 0 ≤ β/l.val/τ)]


end
end YMCS.Torus.Vacuum.Slice
