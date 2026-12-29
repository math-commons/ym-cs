import LoopTimeChargeForm
/-!
# Sufficient single-bond criteria for a charged transfer form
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

namespace Charge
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


variable [ν.IsMulRightInvariant] {f : G → ℂ}

lemma admit (l : PositiveType f) (e : Continuous K.uncurry)
    (r : ℝ → G) {m' : ℕ} (w : ∀ t g,
      Complex.exp ((m':ℂ) * (↑(n+1 : ℕ)) * angle t) * f g = f ((r t)^(n+1)*g))
    {D : ℝ} {z : J → ℝ} (v : ∀ j, -D ≤ z j)
    (y : ∀ t, ρ (r t)⁻¹ = energy z (angle t)) :
    Admits D m' n (fun t =>
      ∫ x, ∫ a, ∫ g, f (closing a g) * (kernel act K x (twist (r t)⁻¹ (follow a g) g) *
        spin ρ M x g) ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1))) := by
  have A := dress_cont (raw_cont q c u) b p
  have H := dress_cov (raw_cov q m s d) M
  let Q := dress (raw act φ ρ) M
  let α := up X G
  let F : Form (I × J) D :=
    ⟨step (μ.prod ν) α Q 1,seam (μ.prod ν) ν α Q f,
      fun i => z i.2,step_pos _ A _,seam_pos _ _ A up_cont l,
      seam_commute _ A H ν up_cont l.cont,fun i => v i.2⟩
  refine ⟨_,inferInstance,inferInstance,F,fun t => ?_⟩
  have h := tilted μ ν q c m s d u b p l.cont e (r t) (w t)
  dsimp only at h
  rw [y,repeat_energy] at h
  exact h

end Charge

#print axioms Charge.admit

end YMCS.Torus.WilsonLoop.Time
