import StripCutWordBandEventL2Gauge
/-! Data processing for two successive observations and a criterion for lossless spatial reduction in terms of all gauge-invariant finite readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

variable {proj : X → Y}

theorem Valid.process {Z : Type} [MeasurableSpace Z] {q : Y → Z}
    (e : Valid ρ ν) (a : Measurable proj) (b : Measurable q) :
    seen ρ ν (q ∘ proj) ≤ seen ρ ν proj := by
  have u := ((e.project a).1.project b).2
  have y : (ν.map proj).map q = ν.map (q ∘ proj) := by
    ext1 S h
    rw [VectorMeasure.map_apply _ b h,VectorMeasure.map_apply _ a (b h),
      VectorMeasure.map_apply _ (b.comp a) h]
    rfl
  unfold seen at u ⊢
  rwa [Measure.map_map b a,y] at u

def Sufficient (N : Shape) (z : Links N → Y) :=
  ∀ n, ∀ f : Links N → Fin (n+2), Measurable f → Invariant N f →
    ∃ q : Y → Fin (n+2), Measurable q ∧ f = q ∘ z

theorem lossless (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) {obs : SliceSpace A B → Y}
    (a : Measurable obs) (b : Sufficient (dim 1 A B) obs) :
    let ρ := baseLaw β k A B m s r
    let ν := change β k u m s r
    seen ρ ν obs = value ρ ν := by
  intro ρ ν
  have e : Valid ρ ν := (finite p k u m r z).1
  refine le_antisymm (e.project a).2 ?_
  apply (gauge p k u m r z (show 0 ≤ seen ρ ν obs from information_nn _ _)).mp
  intro n f l q
  obtain ⟨j,y,d⟩ := b n f l q
  change histogram ρ ν f ≤ _
  rw [e.hist l,d]
  exact e.process a y

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
