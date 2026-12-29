import SpinReduction
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem reduced_positive (h : energy U = 0) : (reduced U).PosDef := by
  have m (i j : Axis) : (lap U i * lap U j).PosSemidef := by
    rw [lap_cross h,Matrix.star_eq_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have v := ((m 0 1).add (m 0 2)).add (m 1 2)
  have q : (1 : Space N).PosDef := Matrix.PosDef.one
  rw [reduced,show 4 = 2+2 from rfl,add_smul,two_smul,two_smul]
  exact ((q.add q).add (q.add q)).add_posSemidef (v.add v)

theorem determinant_blocks (h : energy U = 0) :
    0 < (fromBlocks (A U) (B U) (C U) (D U)).det := by
  rw [blocks h]
  exact (reduced_positive h).det_pos
end
end YMCS.Torus.WilsonFlat
