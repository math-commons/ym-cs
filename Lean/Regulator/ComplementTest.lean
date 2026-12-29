import PhysicalReturn
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Test
variable (f : Test M) (Y : Laws M)

def rest : Test M where
  w V := 1 - f.w V
  meas := measurable_const.sub f.meas
  lo V := sub_nonneg.mpr (f.hi V)
  hi V := sub_le_self _ (f.lo V)

lemma rest_pure : f.rest.pure Y = Y.zE - f.pure Y := by
  simp only [pure,rest,mul_sub,mul_one,Laws.zE,integral_sub Y.ie (f.weight Y.ie)]

lemma rest_pair : f.rest.doubled Y = Y.zP - f.doubled Y := by
  simp only [doubled,rest,mul_sub,mul_one,Laws.zP,integral_sub Y.ip (f.weight Y.ip)]

lemma rest_mass : f.rest.variation Y = Y.mass - f.variation Y := by
  simp only [variation,rest,mul_sub,mul_one,Laws.mass,
    integral_sub Y.ia.norm (f.weight Y.ia.norm)]

lemma tested : Integrable (fun V => f.w V • Y.a V) (prior M) :=
  Y.ia.bdd_smul _ f.meas.aestronglyMeasurable (Eventually.of_forall f.bdd)

lemma rest_signed : f.rest.signed Y = Y.trace - f.signed Y := by
  simp only [signed,rest,sub_smul,one_smul,Laws.trace,integral_sub Y.ia (f.tested Y)]

lemma split_eq {g : Test M} (e : ∀ V, f.w V = g.w V) : f = g := by
  cases f
  cases g
  congr
  exact funext e

end Test

namespace Cut
variable (c : Cut l M) (hs : 0 ≤ s) (Y : Laws (fine l M))

lemma fail_eq : c.fail hs = (Test.back c hs (Test.sure M)).rest :=
  Test.split_eq _ (c.complement hs)

lemma omit_pure : (c.fail hs).pure Y = Y.zE - (Y.out c hs).zE := by
  rw [c.fail_eq hs,Test.rest_pure,← Test.empty c]
  simp only [Test.pure,Test.sure,mul_one,Laws.zE]

lemma omit_pair : (c.fail hs).doubled Y = Y.zP - (Y.out c hs).zP := by
  rw [c.fail_eq hs,Test.rest_pair,← Test.pair c]
  simp only [Test.doubled,Test.sure,mul_one,Laws.zP]

end Cut

end
end YMCS.Torus.Vacuum.Comparison
