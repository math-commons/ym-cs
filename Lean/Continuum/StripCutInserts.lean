import StripCutCharged
/-! One finite transfer matrix works for all bounded slice masks and every height. The signed measure here uses the polynomial Wilson factor. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

abbrev SliceTest (A B : ℕ) := Mask (Links (dim 1 A B))

def sliced (u : SliceTest A B) (m n : ℕ) :
    Mask (Field (dim (height2 (m+1) (n+1)) A B)) :=
  onField ((height A B (positive_height (m+1) (n+1))).trans (span_eq m n)) u

def finiteValue (β : ℝ) (k : ℤ) (j : ℕ) (u : SliceTest A B) (m n : ℕ) :=
  (measuredCharge β j k.natAbs (sliced u m n)).re /
    signedSum β k.natAbs j (dim (height2 (m+1) (n+1)) A B)

def Inserts (H : Panel) (β : ℝ) (k : ℤ) (A B j : ℕ) :=
  ∀ u : SliceTest A B, ∃ P : WilsonSlice.Mat H.J, P.PosSemidef ∧ (H.T-P).PosSemidef ∧
    ∀ m n : ℕ, reflected H P (m+1) (n+1) = measuredCharge β j k.natAbs (sliced u m n)

set_option maxHeartbeats 900000 in
theorem signed_inserts (p : 0 ≤ β) (k : ℤ) (A B j : ℕ) :
    ∃ H : Panel, Reads H β k A B j ∧ Inserts H β k A B j := by
  let D := dim 1 A B
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) k.natAbs
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  refine ⟨⟨I,i,inferInstance,T.heat (sides D),T.positive⟩,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨z,t,_⟩ := trace_lower p j k.natAbs (dim (n+1) A B)
    rw [Bridge.Chart.signedSum,t,Complex.ofReal_re,← t,charged (height A B q) p j h]
    exact T.trace_powers n
  intro u
  refine ⟨T.value (sides D) (slice (Line D) u),mask_positive T _,mask_dom T _,?_⟩
  intro m n
  exact slice_identity (N := dim (height2 (m+1) (n+1)) A B) (p := p) (j := j) (h := h)
    ((height A B (positive_height (m+1) (n+1))).trans (span_eq m n)) T u

theorem Inserts.matrix (p : 0 ≤ β) (z : Reads H β k A B j) (a : Inserts H β k A B j)
    (u : SliceTest A B) :
    ∃ P : MatrixEntries, Bounded P 1 ∧ ∀ (δ c : ℝ) (_ : 0 < δ) (m n : ℕ),
      normalized (weights H c δ) P (δ*height2 (m+1) (n+1)) (δ*(m+1:ℕ)) (δ*(n+1:ℕ)) =
        finiteValue β k j u m n := by
  obtain ⟨P,b,d,l⟩ := a u
  refine ⟨transmit H P,transmit_bound b d,?_⟩
  intro δ c q m n
  rw [Reads.ratio p z q,quotient,l,z _ (positive_height _ _),Complex.ofReal_re]
  rfl

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
