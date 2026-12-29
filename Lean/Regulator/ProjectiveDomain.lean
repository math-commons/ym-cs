import UniformAngleBall
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

def Front (V : Field M) := ∀ e, 0 < ((V e).val 0 0).re

open scoped Matrix.Norms.L2Operator in
lemma front_radius : ∃ d : ℝ, 0 < d ∧ ∀ {N : Shape} {V : Field N}, Small d V → Front V := by
  have c : Continuous (fun v : SU => (v.val 0 0).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  obtain ⟨d,p,z⟩ := Metric.mem_nhds_iff.mp ((c.tendsto 1).eventually
    (lt_mem_nhds (by simp : (0:ℝ) < ((1:SU).val 0 0).re)))
  refine ⟨d,p,fun {N V} h e => z (show V e ∈ Metric.ball 1 d from ?_)⟩
  exact (deq _ _).symm.trans_lt (h e)

lemma front_lift (x : Space M) : Front (lift x) := by
  intro i
  change 0 < ((curve (x i) 1).val 0 0).re
  rw [YMCS.Ward.Link.normalized]
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,YMCS.Ward.Link.header,mul_one]
  exact inv_pos.mpr (zero_lt_one.trans_le (size_line _))

lemma from_front {V : Field (fine l M)} (a : Front V) (t : OnTree l M V) :
    rawPoint (rawCoord l M V) = V := by
  rw [rawPoint,return_tree t]
  exact funext fun e => recover V e (a e)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {U : E → Field M}

theorem coords (h : FieldAt U x) (z : Front (U x)) :
    ContDiffAt ℝ ω (fun a => coord (U a)) x := by
  apply contDiffAt_pi.mpr
  intro e
  apply contDiffAt_pi.mpr
  intro i
  apply ((Germ.real (h e 0 0)).inv (z e).ne').mul
  unfold color
  split_ifs <;> simp only [Complex.ofReal_re]
  · exact imag (h e 0 0)
  · exact Germ.real (h e 0 1)
  · exact imag (h e 0 1)

theorem front_open (h : FieldAt U x) (a : Front (U x)) :
    ∀ᶠ y in 𝓝 x, Front (U y) :=
  eventually_all.mpr fun e =>
    (Germ.real (h e 0 0)).continuousAt.tendsto.eventually (lt_mem_nhds (a e))

end
end YMCS.Torus.Vacuum.Slice.Continuation
