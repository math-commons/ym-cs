import TrackChain
/-!
# Integrate the temporal bonds independently, keeping the ordered spin factors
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J}
variable (q : Rotation G J ρ) (c : Continuous act.uncurry) (u : ∀ i, Continuous (φ i))

variable [ν.IsHaarMeasure] [SecondCountableTopology G]
variable (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ y x, K y x = ∑ i, conj (φ i y) * φ i x)
    (k : Continuous K.uncurry)
include q c u m s d k

variable [DecidableEq I] [DecidableEq J] {n : ℕ}

lemma temporal (x : Rows X n) (B : Fin (n+1) → Mat J) :
    let Q i := image ν act φ ρ (x i)
    (∫ v, kernel act K x v * trace (Bridge.product (fun i => ρ (v i)⁻¹ * B i))
      ∂(iid ν (n+1))) = trace (rprod (fun i => Q i * B i * (Q i)ᴴ)) := by
  let U (i : Fin (n+1)) (g : G) := K (x (finRotate _ i)) (act g (x i)) • ρ g
  have t (i) : Continuous (U i) :=
    (k.comp (continuous_const.prodMk (c.comp (continuous_id.prodMk continuous_const)))).smul
      (continuous_matrix q.smooth)
  haveI : ν.IsInvInvariant := ⟨(Strip.inverse_law (ν:=ν)).map_eq⟩
  let Y (i : Fin (n+1)) (g : G) := U i g⁻¹ * B i
  have a (i) : Continuous (Y i) := ((t i).comp continuous_inv).matrix_mul continuous_const
  let Q i := image ν act φ ρ (x i)
  have e (i) : (∫ g, Y i g ∂ν) = (Q (finRotate _ i))ᴴ * Q i * B i := by
    have y : (∫ g, U i g ∂ν) = (Q (finRotate _ i))ᴴ * Q i := by
      ext j l
      rw [Strip.mean_entry (intm _ (t i))]
      exact (gram_entry ν q c u m s d _ _ j l).symm
    unfold Y
    rw [right _ _ (B:=fun g => U i g⁻¹) ((t i).comp continuous_inv),integral_inv_eq_self (U i),y]
  dsimp only
  rw [chain]
  have z := tr_average ν a
  simp_rw [e] at z
  refine Eq.trans ?_ z
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Y,U,smul_mul_assoc,← reverse_eq,product_smul,trace_smul,smul_eq_mul,kernel]

#print axioms temporal

end Track
end YMCS.Torus.WilsonLoop.Time
