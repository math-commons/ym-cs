import StripCutWordSew
import StripCutMixGate
/-! The exact word observable on the original periodic lattice and its signed charged representation at every polynomial degree. -/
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
variable {d : ℕ}

abbrev Word (A B d : ℕ) := Fin (d+1) → SliceTest A B

def fieldWord (e : (N 2).val = span d m n + 1) (u v : Tape (Links N) d) : Mask (Field N) :=
  (sandwich (Line N) u v m n).pull (p := fun U => openAt (slices e U))
    ((show Measurable (fun a : Ribbon N (span d m n) => openAt a) by unfold openAt; fun_prop).comp
      (slices_cont e).measurable)

lemma positions (e : (N 2).val = span d m n + 1) (u v : Tape (Links N) d) (U : Field N) :
    (fieldWord e u v).f U =
      (∏ i, (v i).f (links e U ⟨i.val,by unfold span; omega⟩)) *
      ∏ i, (u i).f (links e U ⟨d+1+n+1+(d-i.val),by unfold span; omega⟩) :=
  read_sandwich u v m n (openAt (slices e U))

set_option maxHeartbeats 600000 in
theorem sandwich_identity {p : 0 ≤ β} {F : AllMat (Row N) → WilsonSlice.Mat J}
    {h : Amplifies (fun z => z^r) F} [DecidableEq I]
    (e : (N 2).val = span d m n + 1) (T : Gate (model p j h) I) (u v : Tape (Links N) d) :
    let P := fun w => T.value (sides N) (slice (Line N) w)
    let L := T.heat (sides N)
    trace (L^(m+1) * (chain P d u)ᴴ * L^(n+1) * chain P d v) = measuredCharge β j r (fieldWord e u v) := by
  dsimp only
  rw [← sandwich_value,T.cyclic]
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) (span d m n)) :=
    split_law e
  rw [← q.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (fieldWord e u v).f U • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e]

def wordMask (u v : Word A B d) (m n : ℕ) :
    Mask (Field (dim (size d (m+1) (n+1)) A B)) :=
  fieldWord ((height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)) u v

def entryWord (β : ℝ) (k : ℤ) (u v : Word A B d) (m n : ℕ) :=
  expected β k (wordMask u v m n)


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
