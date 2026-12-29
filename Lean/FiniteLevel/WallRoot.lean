import WallCircuit
/-!
# Split each positive spatial weight between the neighboring time steps
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.L2Operator
variable [DecidableEq J]

def root (B : Mat J) : Mat J := CFC.sqrt B

lemma root_mul {B : Mat J} (p : B.PosSemidef) : root B * root B = B :=
  CFC.sqrt_mul_sqrt_self B p.nonneg

lemma root_adj (B : Mat J) : (root B)ᴴ = root B :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B))

theorem root_smooth {M : X → Mat J} (h : Continuous M) (p : ∀ x, (M x).PosSemidef) :
    Continuous (fun x => root (M x)) :=
  CFC.continuousOn_sqrt.comp_continuous h (fun x => (p x).nonneg)

variable [Group G] [MeasurableSpace G] {ν : Measure G} (W : Open X G J ν)

def symmetric : Step X G J where
  run y x v := root (W.M y) * W.P y x v * root (W.M x)
  cont := by
    have t := root_smooth W.m W.positive
    exact ((t.comp continuous_fst).matrix_mul W.p).matrix_mul (t.comp continuous_snd.fst)

theorem symmetric_reverse (y x : X) (v : G) :
    ((symmetric W).run y x v)ᴴ = (symmetric W).run x y v⁻¹ := by
  simp only [symmetric,conjTranspose_mul,root_adj,W.reflect,Matrix.mul_assoc]

#print axioms root_mul
#print axioms root_adj
#print axioms root_smooth
#print axioms symmetric_reverse

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
