import StripCutMixSew
/-! One common signed gate simultaneously represents every ordered pair of bounded masks. This preserves the complex cross entries. -/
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
namespace Mixed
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

def fieldMask (e : (N 2).val = span2 m n + 1) (u v : Mask (Links N)) : Mask (Field N) :=
  (ordered (Line N) u v m n).pull (p := fun U => openAt (slices e U))
    ((show Measurable (fun a : Ribbon N (span2 m n) => openAt a) by unfold openAt; fun_prop).comp
      (slices_cont e).measurable)

lemma positions (e : (N 2).val = span2 m n + 1) (u v : Mask (Links N)) (U : Field N) :
    (fieldMask e u v).f U =
      v.f (links e U 0) * u.f (links e U ⟨n+2,by unfold span2; omega⟩) :=
  read_ordered u v m n (openAt (slices e U))

set_option maxHeartbeats 600000 in
theorem ordered_identity {p : 0 ≤ β} {F : AllMat (Row N) → WilsonSlice.Mat J}
    {h : Amplifies (fun z => z^r) F} [DecidableEq I]
    (e : (N 2).val = span2 m n + 1) (T : Gate (model p j h) I) (u v : Mask (Links N)) :
    let P := fun w => T.value (sides N) (slice (Line N) w)
    let L := T.heat (sides N)
    trace (L^(m+1) * (P u)ᴴ * L^(n+1) * P v) = measuredCharge β j r (fieldMask e u v) := by
  dsimp only
  rw [← ordered_value,T.cyclic]
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) (span2 m n)) :=
    split_law e
  rw [← q.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (fieldMask e u v).f U • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e]

def masks (u v : SliceTest A B) (m n : ℕ) :
    Mask (Field (dim (height2 (m+1) (n+1)) A B)) :=
  fieldMask ((height A B (positive_height (m+1) (n+1))).trans (span_eq m n)) u v

def exactEntry (β : ℝ) (k : ℤ) (u v : SliceTest A B) (m n : ℕ) :=
  expected β k (masks u v m n)

lemma diagonal (β : ℝ) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    exactEntry β k u u m n = exactPair β k u m n := rfl

def cross (H : Panel) (P Q : WilsonSlice.Mat H.J) (m n : ℕ) :=
  (H.T^m * Pᴴ * H.T^n * Q).trace

def Realizes (H : Panel) (β : ℝ) (k : ℤ) (A B j : ℕ) :=
  ∃ P : SliceTest A B → WilsonSlice.Mat H.J,
    (∀ u, (P u).PosSemidef ∧ (H.T-P u).PosSemidef) ∧
    ∀ u v (m n : ℕ), cross H (P u) (P v) (m+1) (n+1) =
      measuredCharge β j k.natAbs (masks u v m n)

set_option maxHeartbeats 1000000 in
theorem realize (p : 0 ≤ β) (k : ℤ) (A B j : ℕ) :
    ∃ H : Panel, Reads H β k A B j ∧ Realizes H β k A B j := by
  let D := dim 1 A B
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) k.natAbs
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  refine ⟨⟨I,i,inferInstance,T.heat (sides D),T.positive⟩,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨z,t,_⟩ := trace_lower p j k.natAbs (dim (n+1) A B)
    rw [Bridge.Chart.signedSum,t,Complex.ofReal_re,← t,charged (height A B q) p j h]
    exact T.trace_powers n
  refine ⟨fun u => T.value (sides D) (slice (Line D) u),fun u =>
    ⟨mask_positive T _,mask_dom T _⟩,?_⟩
  intro u v m n
  exact ordered_identity (N := dim (height2 (m+1) (n+1)) A B) (p := p) (j := j) (h := h)
    ((height A B (positive_height (m+1) (n+1))).trans (span_eq m n)) T u v

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
