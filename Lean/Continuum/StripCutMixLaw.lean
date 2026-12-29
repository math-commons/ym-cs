import StripCutMixTrace
/-! Return to the original complex signed expectation. Uniform variation bounds are independent of the chosen pair. -/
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

def approxEntry (β : ℝ) (k : ℤ) (j : ℕ) (u v : SliceTest A B) (m n : ℕ) :=
  orient k (measuredCharge β j k.natAbs (masks u v m n) /
    (Bridge.Chart.signedSum β k.natAbs j (dim (height2 (m+1) (n+1)) A B) : ℂ))

lemma entry_error (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : SliceTest A B) (m n : ℕ) :
    dist (exactEntry β k u v m n) (approxEntry β k j u v m n) ≤
      variation β k (dim (height2 (m+1) (n+1)) A B) j := by
  have h : exactEntry β k u v m n =
      orient k (∫ z, (masks u v m n).f z • fullLaw β k z ∂prior _) := by
    rw [exactEntry,expected_sign p,orient]
    split <;> rfl
  rw [h,approxEntry,dist_comm,dist_eq_norm,← map_sub,orient_norm]
  exact compare_laws β k _ _

theorem entry_limit (p : 0 ≤ β) (k : ℤ) (u v : SliceTest A B) (m n : ℕ) :
    Tendsto (fun j => approxEntry β k j u v m n) atTop (𝓝 (exactEntry β k u v m n)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun j => ?_) (variation_limit p k (dim (height2 (m+1) (n+1)) A B)))
  rw [dist_comm]
  exact entry_error p k j u v m n

def kernel (H : Panel) (k : ℤ) (P : ℕ → WilsonSlice.Mat H.J) (m n i l : ℕ) :=
  orient k (cross H (P i) (P l) m n / ((H.T ^ height2 m n).trace.re : ℂ))

lemma kernel_form (H : Panel) (k : ℤ) (P : ℕ → WilsonSlice.Mat H.J) (m n : ℕ)
    (D : Finset ℕ) (z : ℕ → ℂ) :
    form D z (kernel H k P m n) = (quotient H (mix D (orient k ∘ z) P) m n : ℂ) := by
  unfold kernel
  rw [form_orient,form_div,cross_sum,reflected_real,← Complex.ofReal_div,orient_real]
  rfl

theorem Realizes.all_entries (e : Realizes H β k A B j) (l : Reads H β k A B j)
    (U : ℕ → SliceTest A B) :
    ∃ P : ℕ → WilsonSlice.Mat H.J, (∀ i, Bounded (transmit H (P i)) 1) ∧
    ∀ m n : ℕ, (fun i r => approxEntry β k j (U i) (U r) m n) = kernel H k P (m+1) (n+1) := by
  obtain ⟨P,h,d⟩ := e
  refine ⟨P ∘ U,fun i => transmit_bound (h _).1 (h _).2,?_⟩
  intro m n
  funext i r
  rw [approxEntry,kernel,l _ (positive_height _ _),Complex.ofReal_re,Function.comp_apply,
    Function.comp_apply,d]

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
