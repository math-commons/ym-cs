import StripCutWordGate
import StripCutMixLaw
/-! One common panel and one insertion rule work for every word length. The approximation error is uniform in all of the factors. -/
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

def RealizesWords (H : Panel) (β : ℝ) (k : ℤ) (A B j : ℕ) :=
  ∃ P : SliceTest A B → WilsonSlice.Mat H.J,
    (∀ u, (P u).PosSemidef ∧ (H.T-P u).PosSemidef) ∧
    ∀ (d : ℕ) (u v : Word A B d) (m n : ℕ), cross H (chain P d u) (chain P d v) (m+1) (n+1) =
      measuredCharge β j k.natAbs (wordMask u v m n)

set_option maxHeartbeats 2400000 in
theorem realize_words (p : 0 ≤ β) (k : ℤ) (A B j : ℕ) :
    ∃ H : Panel, Reads H β k A B j ∧ RealizesWords H β k A B j := by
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
  intro d u v m n
  change trace ((T.heat (sides D))^(m+1) *
    (chain (fun w => T.value (sides D) (slice (Line D) w)) d u)ᴴ *
    (T.heat (sides D))^(n+1) * chain (fun w => T.value (sides D) (slice (Line D) w)) d v) = _
  exact sandwich_identity (N := dim (size d (m+1) (n+1)) A B) (p := p) (j := j) (h := h)
    ((height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)) T u v

def approxWord (β : ℝ) (k : ℤ) (j : ℕ) (u v : Word A B d) (m n : ℕ) :=
  orient k (measuredCharge β j k.natAbs (wordMask u v m n) /
    (Bridge.Chart.signedSum β k.natAbs j (dim (size d (m+1) (n+1)) A B) : ℂ))

lemma word_error (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : Word A B d) (m n : ℕ) :
    dist (entryWord β k u v m n) (approxWord β k j u v m n) ≤
      variation β k (dim (size d (m+1) (n+1)) A B) j := by
  have h : entryWord β k u v m n =
      orient k (∫ z, (wordMask u v m n).f z • fullLaw β k z ∂prior _) := by
    rw [entryWord,expected_sign p,orient]
    split <;> rfl
  rw [h,approxWord,dist_comm,dist_eq_norm,← map_sub,orient_norm]
  exact compare_laws β k _ _

theorem word_limit (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m n : ℕ) :
    Tendsto (fun j => approxWord β k j u v m n) atTop (𝓝 (entryWord β k u v m n)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun j => ?_) (variation_limit p k (dim (size d (m+1) (n+1)) A B)))
  rw [dist_comm]
  exact word_error p k j u v m n


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
