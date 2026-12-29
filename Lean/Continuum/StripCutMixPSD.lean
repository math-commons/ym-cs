import StripCutMixGram
import StripCutMixLaw
/-! The actual untruncated signed Gibbs ratios form a Hermitian positive matrix for any countable list of bounded real masks. -/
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

def exactTable (β : ℝ) (k : ℤ) (u : ℕ → SliceTest A B) (m n : ℕ) : Table :=
  fun i l => exactEntry β k (u i) (u l) m n

theorem kernel_positive (p : 0 ≤ β) (e : Reads H β k A B j)
    (P : ℕ → WilsonSlice.Mat H.J) (m n : ℕ) : positive (kernel H k P m n) := by
  intro D z
  rw [kernel_form,Complex.zero_le_real,quotient,e _ (positive_height _ _),Complex.ofReal_re]
  exact div_nonneg (reflected_nonneg _ _ _ _) (signed_pos p _ _ _).le

theorem exact_positive (p : 0 ≤ β) (k : ℤ) (u : ℕ → SliceTest A B) (m n : ℕ) :
    positive (exactTable β k u m n) := by
  let V := fun j i l => approxEntry β k j (u i) (u l) m n
  refine positive.closed (B := V) (.of_forall fun j => ?_) (fun i l => entry_limit p k _ _ _ _)
  obtain ⟨H,e,b⟩ := realize p k A B j
  obtain ⟨P,_,w⟩ := b.all_entries e u
  change positive (fun i r => approxEntry β k j (u i) (u r) m n)
  rw [w]
  exact kernel_positive p e P (m+1) (n+1)

theorem exact_gram (p : 0 ≤ β) (k : ℤ) (u : ℕ → SliceTest A B) (m n : ℕ) :
    (Matrix.of (exactTable β k u m n)).PosSemidef :=
  (exact_positive p k u m n).gram

lemma exact_conj (p : 0 ≤ β) (k : ℤ) (u v : SliceTest A B) (m n : ℕ) :
    conj (exactEntry β k u v m n) = exactEntry β k v u m n := by
  let W := fun i : ℕ => if i = 0 then u else v
  have a := (exact_positive p k W m n).hermitian
  exact congrArg (fun Z => Z 1 0) a.eq

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
