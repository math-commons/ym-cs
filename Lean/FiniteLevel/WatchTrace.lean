import WatchWheel
/-!
# Recovering the one-link action change with an arbitrary history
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
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] {n : ℕ}
variable [DecidableEq I] [DecidableEq J]
    {act : G → X → X} {K : X → X → ℂ}
    {φ : I → X → ℂ} {ρ : G → Mat J} {M : X → Mat J}

variable (q : Rotation G J ρ) (c : Continuous act.uncurry)
    (m : ∀ a b x, act (a*b) x = act a (act b x))
    (s : ∀ a y x, K (act a y) (act a x) = K y x)
    (d : ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y) (u : ∀ i, Continuous (φ i))
    (b : Continuous M) (p : ∀ x, (M x).PosSemidef)
include q c m s d u b p
variable {f : Fin (n+1) → X → ℂ}

lemma expand (l : ∀ i, Continuous (f i)) (r : G) :
    let Q := dress (raw act φ ρ) M
    trace (wheel (fun i => observed μ ν Q (f i)) * repeatMat I (ρ r⁻¹)) =
      ∫ g, ∫ x, ∫ h, watch f x * (kernel act K x (between h g) *
        spin ρ M x (kick r (h 0) (between h g)))
        ∂(iid ν (n+1)) ∂(iid μ (n+1)) ∂ν := by
  dsimp only
  have a := dress_cont (raw_cont q c u) b p
  have y := dress_cov (raw_cov q m s d) M
  rw [open_trace μ ν a y l]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  rw [pair_mean μ ν ((marked_cont a l g).matrix_mul continuous_const).matrix_trace]
  simp_rw [separate,smul_mul_assoc,trace_smul,smul_eq_mul,joined_eq _ _ _ _ _ p,joined_raw q m s d]

variable [ν.IsMulRightInvariant]

theorem identity (e : Continuous K.uncurry) (l : ∀ i, Continuous (f i)) (r : G) :
    let Q := dress (raw act φ ρ) M
    trace (wheel (fun i => observed μ ν Q (f i)) * repeatMat I (ρ r⁻¹)) =
      ∫ x, ∫ a, ∫ v, watch f x * (kernel act K x (kick r⁻¹ a v) * spin ρ M x v)
        ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1)) := by
  dsimp only
  rw [expand μ ν q c m s d u b p l]
  have y := swap_row μ ν (K:=fun x v => watch f x * kernel act K x v)
    (D:=spin ρ M) (((watch_cont l).comp continuous_fst).mul (kernel_cont c e))
    (spin_cont q b) r
  simpa only [mul_assoc] using y

#print axioms expand
#print axioms identity

end Watch
end YMCS.Torus.WilsonLoop.Time
