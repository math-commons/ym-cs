import WeaveDiagonal
/-!
# Weight a projected temporal panel by an arbitrary spatial observable
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {X G : Type} [Group X] [Group G] [TopologicalSpace X] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [CompactSpace X] [CompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    (μ : Measure X) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ}
variable {Q : X × G → Matrix I J ℂ} {u v : X → ℂ}

def piece (Q : X × G → Matrix I J ℂ) (u : X → ℂ) (g : G) (z : X × G) :=
  u z.1 • panel (up X G) Q g z

def sliceStep (Q : X × G → Matrix I J ℂ) (u : X → ℂ) (g : G) :=
  ∫ z, piece Q u g z ∂(μ.prod ν)

def observed (Q : X × G → Matrix I J ℂ) (u : X → ℂ) :=
  ∫ g, sliceStep μ ν Q u g ∂ν

omit [CompactSpace X] [CompactSpace G] [MeasurableSpace X] [MeasurableSpace G]
  [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G] [Fintype I] in
lemma joint (a : Continuous Q) (h : Continuous u) :
    Continuous (piece Q u).uncurry :=
  ((h.comp continuous_fst).comp continuous_snd).smul (panel_joint up_cont a)

omit [CompactSpace X] [CompactSpace G] [MeasurableSpace X] [MeasurableSpace G]
  [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G] [Fintype I] in
lemma piece_cont (a : Continuous Q) (h : Continuous u) (g : G) :
    Continuous (piece Q u g) :=
  (h.comp continuous_fst).smul (panel_cont a _ _)

omit [SecondCountableTopology X] in
lemma step_cont (a : Continuous Q) (h : Continuous u) :
    Continuous (sliceStep μ ν Q u) :=
  smooth _ (joint a h)

omit [CompactSpace X] [CompactSpace G] [MeasurableSpace X] [MeasurableSpace G]
  [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G] [TopologicalSpace X] [TopologicalSpace G]
  [IsTopologicalGroup X] [IsTopologicalGroup G] in
lemma compose (c : Covariant (up X G) Q) (u v : X → ℂ) (g h : G) (x y : X × G) :
    piece Q u g x * piece Q v h y =
      piece Q u (h*g) x * piece Q v 1 (up X G h * y) := by
  have r := c h (up X G g * x) y
  rw [← mul_assoc,← map_mul] at r
  simp only [piece,smul_mul_assoc,mul_smul_comm,panel,map_one,one_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q (up X G (h*g)*x))ᴴ,r]
  simp only [up_apply]

#print axioms joint
#print axioms step_cont
#print axioms compose

end Watch
end YMCS.Torus.WilsonLoop.Time
