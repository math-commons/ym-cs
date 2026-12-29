import FaceEvents
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem triangular (A B C D : Matrix ι ι ℂ) (h : Commute C D) (v : D.det ≠ 0) :
    (fromBlocks A B C D).det = (A*D-B*C).det := by
  have e : fromBlocks A B C D * fromBlocks D 0 (-C) 1 = fromBlocks (A*D-B*C) B 0 D := by
    rw [fromBlocks_multiply]
    simp [h.eq,sub_eq_add_neg]
  have a := congrArg Matrix.det e
  rw [det_mul,det_fromBlocks_zero₁₂,det_one,mul_one,det_fromBlocks_zero₂₁] at a
  exact mul_right_cancel₀ v a

/-- Only the bottom blocks have to commute. The pivot may be singular. -/
theorem commuting_blocks (A B C D : Matrix ι ι ℂ) (h : Commute C D) :
    (fromBlocks A B C D).det = (A*D-B*C).det := by
  let E := fun z : ℂ => z • (1 : Matrix ι ι ℂ) + D
  have c : Continuous E := (continuous_id.smul continuous_const).add continuous_const
  have f : Continuous (fun z => (fromBlocks A B C (E z)).det) :=
    (continuous_const.matrix_fromBlocks continuous_const continuous_const c).matrix_det
  have g : Continuous (fun z => (A*E z-B*C).det) :=
    ((continuous_const.mul c).sub continuous_const).matrix_det
  have u : ∀ᶠ z in 𝓝[≠] (0:ℂ), (E z).det ≠ 0 := by
    have m := Polynomial.finite_setOf_isRoot ((-D).charpoly_monic.ne_zero)
    have q : ∀ᶠ z in cofinite, ¬(-D).charpoly.IsRoot z := by
      rw [eventually_iff,mem_cofinite]
      exact m.subset (fun z h => Classical.byContradiction h)
    filter_upwards [q.filter_mono (nhdsNE_le_cofinite _)] with z hz
    rw [Polynomial.IsRoot,eval_charpoly,sub_neg_eq_add] at hz
    have w : (Matrix.scalar ι) z = z • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
    rw [w] at hz
    exact hz
  have y := f.continuousAt.continuousWithinAt (x := (0:ℂ)) (s := {0}ᶜ)
  have t := g.continuousAt.continuousWithinAt (x := (0:ℂ)) (s := {0}ᶜ)
  have d := tendsto_nhds_unique (y.tendsto.congr' (u.mono fun z hz =>
    triangular A B C (E z) (((Commute.one_right C).smul_right z).add_right h) hz)) t
  simpa [E] using d
end
end YMCS.Torus.WilsonFlat
