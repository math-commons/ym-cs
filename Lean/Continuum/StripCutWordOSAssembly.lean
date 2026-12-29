import StripCutWordOSConsistent
/-! A single Hilbert space contains every nested finite window, with the same rate and no common bound on their widths. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {C₀ : ℕ → Law} {m : ℝ}

def assemble (c : Consistent C₀) (w : ∀ n, Spectral (C₀ n).data μ) : Law :=
  ⟨jointTable C₀,μ,c.reflect,c.spectral w⟩

variable (c : Consistent C₀) (w : ∀ n, Spectral (C₀ n).data μ)

def inclusion (n : ℕ) : Link (C₀ n) (assemble c w) where
  index i := min i n
  lag _ := 0
  entry b p i j := by
    simp only [NNReal.coe_zero,add_zero]
    exact c.truncate n p i j

lemma include_origin (n i : ℕ) (p : i ≤ n) :
    (inclusion c w n).lift (origin (C₀ n) i) = origin (assemble c w) i := by
  rw [Link.boundary]
  change T 0 (origin _ (min i n)) = _
  rw [min_eq_left p,T_zero]

theorem assembly_gap : Gap (assemble c w) m ↔ ∀ n, Gap (C₀ n) m :=
  ⟨fun h n => (inclusion c w n).pull_gap h,fun h =>
    gap_of_spectral (c.spectral (fun n => spectral_of_gap (h n)))⟩

theorem assembly_excited : Excited (assemble c w) ↔ ∃ n, Excited (C₀ n) := by
  constructor
  · intro e
    obtain ⟨b,s,p,q,r⟩ := excited_iff.mp e
    by_contra! h
    apply r
    funext i j
    have a : (C₀ (max i j)).data b = (C₀ (max i j)).data s := by
      by_contra u
      exact h (max i j) (excited_of_dynamic ⟨_,_,p,q,u⟩)
    exact congrFun (congrFun a i) j
  rintro ⟨n,h⟩
  exact (inclusion c w n).push_excited h

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
