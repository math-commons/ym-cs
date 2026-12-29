import StripCutWordCeiling
import StripCutWordGrid
/-! Uniform diagonal bound for every exact signed word pair, with no dependence on the width or number of factors. -/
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

lemma reflected_cap {X : Type} {P : X → WilsonSlice.Mat H.J}
    (h : ∀ x, (P x).PosSemidef ∧ (H.T-P x).PosSemidef) (u : Fin (d+1) → X) (m n : ℕ) :
    (reflected H (chain P d u) m n).re ≤ (H.T ^ size d m n).trace.re := by
  let S := insert H.T (univ.image (fun i => P (u i)))
  have a : H.T ∈ S := mem_insert_self _ _
  have y : H.T.PosSemidef := by
    simpa only [sub_add_cancel] using (h (u 0)).2.add (h (u 0)).1
  have b (X) (e : X ∈ S) : X.PosSemidef ∧ (H.T-X).PosSemidef := by
    rcases mem_insert.mp e with rfl|j
    · exact ⟨y,by rw [sub_self]; exact PosSemidef.zero⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    exact h _
  have p := fun X e => (b X e).1
  have l := chain_in (f := P) u (S := S) (fun i =>
    mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  apply trace_ceiling a p (fun X e => (b X e).2) (size d m n)
  rw [show size d m n = m+(d+1)+n+(d+1) by unfold size; omega]
  exact join_product (join_product (join_product (power_product a m)
    (adj_product p l)) (power_product a n)) l

lemma approx_le (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) (m n : ℕ) :
    (approxWord β k j u u m n).re ≤ 1 := by
  obtain ⟨H,e,b⟩ := realize_words p k A B j
  obtain ⟨P,q,w⟩ := b
  have h := reflected_cap q u (m+1) (n+1)
  rw [e _ (size_pos _ _ _),Complex.ofReal_re] at h
  rw [approxWord,← w]
  change (orient k (reflected H (chain P d u) (m+1) (n+1) / _)).re ≤ 1
  rw [reflected_real,← Complex.ofReal_div,orient_real,Complex.ofReal_re]
  exact (div_le_one (signed_pos p _ _ _)).mpr h

theorem entry_le_one (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n : ℕ) :
    (entryWord β k u u m n).re ≤ 1 :=
  le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u u m n))
    (.of_forall fun j => approx_le p k j u m n)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
