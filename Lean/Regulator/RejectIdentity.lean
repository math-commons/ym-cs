import BackwardTest
import HaarEvent
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}


namespace Laws
def trace (Y : Laws M) := ∫ V, Y.a V ∂prior M
end Laws

namespace Cut
variable (c : Cut l M) (hs : 0 ≤ s)

def fail (c : Cut l M) (hs : 0 ≤ s) :=
  Test.back c.reject hs (Test.sure M)

lemma complement (U : Field (fine l M)) :
    (c.fail hs).w U = 1 - (Test.back c hs (Test.sure M)).w U := by
  have g (V : Field M) :
      Test.joint c.reject (Test.sure M) s U V =
      Test.joint (whole l M) (Test.sure M) s U V - Test.joint c (Test.sure M) s U V := by
    simp only [Test.joint,K,whole,reject,Test.sure,mul_one,mul_sub]
  have e : (∫ V, Test.joint (whole l M) (Test.sure M) s U V ∂prior M) = 1 := by
    simp only [Test.joint,K,whole,Test.sure,mul_one,kernel_mass]
  simp only [fail,Test.back,g,integral_sub (Test.joint_int _ _ hs U)
    (Test.joint_int _ _ hs U),e]

lemma kept (Y : Laws (fine l M)) :
    (Y.out c hs).trace = (Test.back c hs (Test.sure M)).signed Y := by
  simpa only [Test.signed,Test.sure,one_smul,Laws.trace] using
    Test.complex c (Test.sure M) hs Y

/-- One signed difference in the telescope. The exponent will be
paid with the positive tests on the input grid of this step. -/
theorem rejection (Y : Laws (fine l M)) :
    Y.trace - (Y.out c hs).trace = (c.fail hs).signed Y := by
  let b := Test.back c hs (Test.sure M)
  have a : Integrable (fun U => b.w U • Y.a U) (prior (fine l M)) :=
    Y.ia.bdd_smul _ b.meas.aestronglyMeasurable (Eventually.of_forall b.bdd)
  rw [c.kept hs,Laws.trace,Test.signed,Test.signed,← integral_sub Y.ia a]
  exact integral_congr_ae (Eventually.of_forall fun U => by
    simp only [b,c.complement hs,sub_smul,one_smul])

theorem pulled_pure (X : Laws (fine l M)) :
    (c.fail hs).pure X = (X.out c.reject hs).zE := by
  rw [fail,← Test.empty c.reject]
  simp only [Test.pure,Test.sure,mul_one,Laws.zE]

theorem pulled_pair (X : Laws (fine l M)) :
    (c.fail hs).doubled X = (X.out c.reject hs).zP := by
  rw [fail,← Test.pair c.reject]
  simp only [Test.doubled,Test.sure,mul_one,Laws.zP]

variable {N : Shape} {W : Laws N} {X Y : Laws (fine l M)} {A θ T D L : ℝ}
    {y : Field (fine l M) → ℝ}

def omitted (r : Run W X Y) (w : W.positive) (g : W.good)
    (h : LocalTilt Y (c.fail hs) A θ y) (k : Tilt W Y T y)
    (e : (X.out c.reject hs).zE / W.zE ≤ Real.exp (-D))
    (p : (X.out c.reject hs).zP / W.zP ≤ Real.exp (-D))
    (b : 0 ≤ θ) (u : θ ≤ 1/2) (a : A + θ*T ≤ L) :
    Calibration.Event ‖Y.trace - (Y.out c hs).trace‖ (W.scale Y) L D := by
  have j : (c.fail hs).rare W X D := by
    rw [Test.rare,pulled_pure,pulled_pair]
    exact ⟨e,p⟩
  refine h.event w (r.pairs g).1 k ((c.fail hs).dominate w (r.pairs g).2 j) b u a ?_
  rw [c.rejection hs]
  exact Test.signed_le _ _

end Cut

end
end YMCS.Torus.Vacuum.Comparison
