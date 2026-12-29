import HaarVariation
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws
variable (X Y : Laws (fine l M)) (c : Cut l M) (hs : 0 ≤ s)

theorem split_density (V : Field M) :
    ((X.out (Cut.whole l M) hs).sub (Y.out c hs)).a V =
      ((X.sub Y).out (Cut.whole l M) hs).a V + (Y.out c.reject hs).a V := by
  let b := Cut.whole l M
  simp only [sub,out,Cut.applyK]
  rw [← integral_sub (b.fiber hs X.ia V) (c.fiber hs Y.ia V),
    ← integral_add (b.fiber (f := fun U => X.a U - Y.a U) hs (X.ia.sub Y.ia) V) (c.reject.fiber hs Y.ia V)]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    simp only [Cut.K,Cut.reject,Cut.whole,b,mul_one,smul_sub,mul_sub,sub_smul]
    abel

/-- Charge only newly discarded trajectories at the mesh of the input.
The discrepancy bounds the return for all subsequent bounded tests. -/
theorem charge :
    ((X.out (Cut.whole l M) hs).sub (Y.out c hs)).mass ≤
      (X.sub Y).mass + (c.fail hs).variation Y := by
  refine le_trans ?_ (add_le_add (full hs (X.sub Y)) (contract c.reject hs Y))
  simp only [mass]
  rw [← integral_add ((X.sub Y).out (Cut.whole l M) hs).ia.norm
    (Y.out c.reject hs).ia.norm]
  refine integral_mono ((X.out (Cut.whole l M) hs).sub (Y.out c hs)).ia.norm
    (((X.sub Y).out (Cut.whole l M) hs).ia.norm.add (Y.out c.reject hs).ia.norm) ?_
  intro V
  simp only [split_density]
  exact norm_add_le _ _

end Laws

end
end YMCS.Torus.Vacuum.Comparison
