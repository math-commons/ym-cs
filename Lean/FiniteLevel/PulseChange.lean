import PulseCircle
/-!
# Moving the single rotation from the determinant to the gauge action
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {G : Type} [Group G] {n : ℕ}
    [TopologicalSpace G] [IsTopologicalGroup G]

lemma kick_cont (r : G) : Continuous (fun z : G × Rows G n => kick r z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases e : i = 0 <;> simp only [kick,e,ite_true,ite_false] <;> fun_prop

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma kick_shift (r a : G) (v : Rows G n) : kick r a v = kick r a (1 : Rows G n) * v := by
  ext i
  simp only [kick,Pi.mul_apply,Pi.one_apply]
  split <;> simp [mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma reverse (r a : G) (v : Rows G n) : kick r a (kick r⁻¹ a v) = v := by
  ext i
  simp only [kick]
  split <;> simp

variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] [ν.IsMulRightInvariant]

lemma exchange {K D : Rows G n → ℂ} (a : Continuous K) (b : Continuous D) (r : G) :
    (∫ g, ∫ h, K (between h g) * D (kick r (h 0) (between h g)) ∂(iid ν (n+1)) ∂ν) =
    ∫ e, ∫ v, K (kick r⁻¹ e v) * D v ∂(iid ν (n+1)) ∂ν := by
  let B (e : G) (v : Rows G n) := K v * D (kick r e v)
  have c : Continuous B.uncurry := (a.comp continuous_snd).mul (b.comp (kick_cont r))
  rw [cocycle ν c]
  refine integral_congr_ae (Eventually.of_forall fun e => ?_)
  dsimp only
  rw [← integral_mul_left_eq_self (B e) (kick r⁻¹ e 1)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [B]
  rw [← kick_shift,reverse]

#print axioms kick_cont
#print axioms exchange

end Pulse
end YMCS.Torus.WilsonLoop.Time
