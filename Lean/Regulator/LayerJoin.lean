import LayerOrder
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))


lemma endX : (axisX l M).endOp U = dirac U := by
  simp only [Leg.endOp,Leg.wide,Leg.longitudinal,axisX,pow_one,one_mul,twice,Fin.sum_univ_three]
  abel

lemma endY : (axisY l M).endOp U = (axisX l M).beginOp U := by
  simp only [Leg.endOp,Leg.beginOp,Leg.wide,Leg.longitudinal,Leg.pivot,axisX,axisY,pow_one,one_mul]
  congr 2
  abel

lemma endZ : (axisZ l M).endOp U = (axisY l M).beginOp U := by
  simp only [Leg.endOp,Leg.beginOp,Leg.wide,Leg.longitudinal,Leg.pivot,axisY,axisZ,pow_one]
  congr 2
  abel

def hinges (l : ℕ+) (M : Shape) := layer l M 0 * layer l M 1 * layer l M 2

lemma beginZ :
    (axisZ l M).beginOp U = 1 + hinges l M * (1 - ∑ i, kernel U i ^ l.val) := by
  simp only [Leg.beginOp,Leg.wide,Leg.longitudinal,Leg.pivot,axisZ,hinges,Fin.sum_univ_three]
  congr 2
  abel
end
end YMCS.Torus.WilsonFree.Layers
