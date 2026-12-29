import StripCutWordRatio
import StripCutWordPanel
import StripCutMixPSD
/-! All word pairs are represented in a common basis, with positive Gram matrices for the untruncated signed law. -/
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

def grid (H : Panel) (k : ℤ) (P : ℕ → WilsonSlice.Mat H.J) (d m n i l : ℕ) :=
  orient k (cross H (P i) (P l) m n / ((H.T ^ size d m n).trace.re : ℂ))

lemma grid_form (H : Panel) (k : ℤ) (P : ℕ → WilsonSlice.Mat H.J) (m n : ℕ)
    (D : Finset ℕ) (z : ℕ → ℂ) :
    form D z (grid H k P d m n) = (wordRatio H d (mix D (orient k ∘ z) P) m n : ℂ) := by
  unfold grid
  rw [form_orient,form_div,cross_sum,reflected_real,← Complex.ofReal_div,orient_real]
  rfl


theorem RealizesWords.entries (e : RealizesWords H β k A B j) (l : Reads H β k A B j)
    (U : ℕ → Word A B d) :
    ∃ P : ℕ → WilsonSlice.Mat H.J, (∀ i, TwoSided (move H d (P i)) 1) ∧
    ∀ m n : ℕ, (fun i r => approxWord β k j (U i) (U r) m n) = grid H k P d (m+1) (n+1) := by
  obtain ⟨P,h,c⟩ := e
  refine ⟨fun i => chain P d (U i),fun i =>
    move_both (cap_chain h (U i)).1 (cap_chain h (U i)).2,?_⟩
  intro m n
  funext i r
  rw [approxWord,grid,l _ (size_pos d _ _),Complex.ofReal_re,c]

def table (β : ℝ) (k : ℤ) (u : ℕ → Word A B d) (m n : ℕ) : Mixed.Table :=
  fun i j => entryWord β k (u i) (u j) m n

lemma grid_pos (p : 0 ≤ β) (e : Reads H β k A B j)
    (P : ℕ → WilsonSlice.Mat H.J) (d m n : ℕ) : positive (grid H k P d m n) := by
  intro D z
  rw [grid_form,Complex.zero_le_real,wordRatio,e _ (size_pos _ _ _),Complex.ofReal_re]
  exact div_nonneg (reflected_nonneg _ _ _ _) (signed_pos p _ _ _).le

theorem table_pos (p : 0 ≤ β) (k : ℤ) (u : ℕ → Word A B d) (m n : ℕ) :
    positive (table β k u m n) := by
  let V := fun j i l => approxWord β k j (u i) (u l) m n
  refine positive.closed (B := V) (.of_forall fun j => ?_) (fun i l => word_limit p k _ _ _ _)
  obtain ⟨H,e,b⟩ := realize_words p k A B j
  obtain ⟨P,_,w⟩ := b.entries e u
  change positive (fun i r => approxWord β k j (u i) (u r) m n)
  rw [w]
  exact grid_pos p e P d (m+1) (n+1)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
