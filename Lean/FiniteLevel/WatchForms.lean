import WatchTrace
/-!
# One finite alphabet produces one adjoint-closed family of transfer matrices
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


variable {L : Type}
structure Choices (X L : Type) [TopologicalSpace X] where
  fn : L → X → ℂ
  cont : ∀ i, Continuous (fn i)
  size : ∀ i x, ‖fn i x‖ ≤ 1
  close : ∀ i, ∃ j, fn j = fun x => conj (fn i x)

def Forms (L : Type) (n : ℕ) (D : ℝ) (F : (Fin (n+1) → L) → ℝ → ℂ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (T : L → Mat I) (z : I → ℝ),
    (∀ i, ∃ j, T j = (T i)ᴴ) ∧ (∀ i, |z i| ≤ D) ∧
    ∀ f t, F f t = trace (wheel (fun i => T (f i)) * Charge.energy z (angle t))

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

variable [ν.IsMulRightInvariant]
theorem forms (e : Continuous K.uncurry) (r : ℝ → G)
    {D : ℝ} {z : J → ℝ} (v : ∀ j, |z j| ≤ D)
    (y : ∀ t, ρ (r t)⁻¹ = Charge.energy z (angle t)) (B : Choices X L) (n : ℕ) :
    Forms L n D (fun f t => ∫ x, ∫ a, ∫ w, watch (fun i => B.fn (f i)) x *
      (kernel act K x (kick (r t)⁻¹ a w) * spin ρ M x w)
      ∂(iid ν (n+1)) ∂ν ∂(iid μ (n+1))) := by
  let Q := dress (raw act φ ρ) M
  refine ⟨I × J,inferInstance,inferInstance,fun i => observed μ ν Q (B.fn i),
    fun i => z i.2,?_,fun i => v _,?_⟩
  · intro i
    obtain ⟨j,l⟩ := B.close i
    exact ⟨j,by dsimp only [Q]; rw [l,observed_star μ ν (dress_cont (raw_cont q c u) b p) (B.cont i)]⟩
  · intro f t
    have h := identity μ ν q c m s d u b p e (f:=fun i => B.fn (f i))
      (fun _ => B.cont _) (r t)
    dsimp only at h
    rw [y,repeat_energy] at h
    exact h.symm

#print axioms forms

end Watch
end YMCS.Torus.WilsonLoop.Time
