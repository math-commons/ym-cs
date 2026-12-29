import MassTests
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}


namespace Test
variable (c : Cut l M) (f : Test M)

def joint (s : ℝ) (U : Field (fine l M)) (V : Field M) :=
  c.K s U V * f.w V

lemma joint_meas (s : ℝ) : Measurable (Function.uncurry (joint c f s)) :=
  (c.measK s).mul (f.meas.comp measurable_snd)

lemma joint_nn (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    0 ≤ joint c f s U V := mul_nonneg (c.nn s U V) (f.lo V)

lemma joint_le (s : ℝ) (U : Field (fine l M)) (V : Field M) :
    joint c f s U V ≤ kernel l M s U V :=
  (mul_le_of_le_one_right (c.nn _ _ _) (f.hi _)).trans
    (mul_le_of_le_one_right (Cut.kernel_nn _ _ _) (c.hi _ _))

lemma joint_bdd (hs : 0 ≤ s) (U : Field (fine l M)) (V : Field M) :
    ‖joint c f s U V‖ ≤ 1 / normal s ^ Fintype.card (Site M × Axis) := by
  rw [Real.norm_of_nonneg (joint_nn _ _ _ _ _)]
  exact (joint_le c f s U V).trans ((le_abs_self _).trans (kernel_bound (l := l) (M := M) hs U V))

lemma joint_int (hs : 0 ≤ s) (U : Field (fine l M)) :
    Integrable (joint c f s U) (prior M) :=
  Integrable.of_bound ((joint_meas c f s).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (Eventually.of_forall fun V => joint_bdd c f hs U V)

def back (c : Cut l M) (hs : 0 ≤ s) (f : Test M) : Test (fine l M) where
  w U := ∫ V, joint c f s U V ∂prior M
  meas := (joint_meas c f s).stronglyMeasurable.integral_prod_right.measurable
  lo U := integral_nonneg fun V => joint_nn _ _ _ U V
  hi U := by
    have k : Integrable (kernel l M s U) (prior M) := by
      rw [show kernel l M s U = joint (Cut.whole l M) (sure M) s U from
        funext fun V => by simp only [joint,Cut.K,Cut.whole,sure,mul_one]]
      exact joint_int _ _ hs U
    exact (integral_mono (joint_int c f hs U) k (joint_le c f s U)).trans_eq (kernel_mass s U)

theorem adjoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hs : 0 ≤ s) {F : Field (fine l M) → E} (h : Integrable F (prior (fine l M))) :
    (∫ V, f.w V • c.applyK s F V ∂prior M) =
    ∫ U, (back c hs f).w U • F U ∂prior (fine l M) := by
  have a : Integrable (Function.uncurry fun U V => joint c f s U V • F U)
      ((prior (fine l M)).prod (prior M)) :=
    (h.comp_fst (prior M)).bdd_smul _ (joint_meas c f s).aestronglyMeasurable
      (Eventually.of_forall fun p => joint_bdd _ _ hs p.1 p.2)
  have k (V) : f.w V • c.applyK s F V = ∫ U, joint c f s U V • F U ∂prior (fine l M) := by
    rw [Cut.applyK,← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun U => by
      simp only [joint,smul_smul,mul_comm])
  simp_rw [k]
  rw [← integral_integral_swap a]
  simp only [integral_smul_const,back]

theorem empty (hs : 0 ≤ s) (Y : Laws (fine l M)) :
    f.pure (Y.out c hs) = (back c hs f).pure Y := by
  simpa only [pure,Laws.out,smul_eq_mul,mul_comm] using adjoint c f hs Y.ie

theorem pair (hs : 0 ≤ s) (Y : Laws (fine l M)) :
    f.doubled (Y.out c hs) = (back c hs f).doubled Y := by
  simpa only [doubled,Laws.out,smul_eq_mul,mul_comm] using adjoint c f hs Y.ip

theorem complex (hs : 0 ≤ s) (Y : Laws (fine l M)) :
    f.signed (Y.out c hs) = (back c hs f).signed Y := adjoint c f hs Y.ia

end Test

end
end YMCS.Torus.Vacuum.Comparison
