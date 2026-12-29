import StripCutWordOSRawNested
/-! An exact pair of tests for the common Hilbert space using only the original unpadded measurements at each probe's own width. -/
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
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

def rawStep (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (ψ φ : ℕ → ℕ)
    (i n a r : ℕ) :=
  Words.reading g k (alone (U i)) (H i) 0 n (φ a) (ψ r)

def RawSignal (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∃ i, ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ r in atTop, δ ≤ rawStep g k U H ψ φ i 0 a r

def RawTriples (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (ψ φ : ℕ → ℕ)
    (m : ℝ) :=
  ∀ i N : ℕ, ∃ n ≥ N, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ r in atTop,
    rawStep g k U H ψ φ i (n+1) a r - exp (-m)*rawStep g k U H ψ φ i n a r < ε

lemma Direct.step (v : Direct g k X₀ H ψ φ A) (i n : ℕ) :
    Nested (rawStep g k X₀ H ψ φ i n) (Mixed.step A.data i n) :=
  (v i ((n:ℝ)+1) (by positivity)).real.sub
    (v i (((n+1:ℕ):ℝ)+1) (by positivity)).real

theorem Direct.criterion (v : Direct g k X₀ H ψ φ A) (p : 0 < m) :
    Gap A m ↔ RawTriples g k X₀ H ψ φ m := by
  rw [gap_iff,A.spectral.sparse_iff p]
  unfold Sporadic RawTriples
  refine forall_congr' fun j => forall_congr' fun _ => exists_congr fun t =>
    and_congr_right fun _ => ?_
  exact sub_nonpos.symm.trans ((v.step j (t+1)).sub ((v.step j t).scale (exp (-m)))).nonpos

theorem Direct.lower (v : Direct g k X₀ H ψ φ A)
    (u : ∀ᶠ a in atTop, ∀ᶠ r in atTop, δ ≤ rawStep g k X₀ H ψ φ i 0 a r) :
    4*δ ≤ ‖center (origin A i)‖^2 :=
  (mul_le_mul_of_nonneg_left ((v.step i 0).lower u) (by norm_num)).trans (sharp_step A i)

theorem Direct.signal (v : Direct g k X₀ H ψ φ A) :
    Excited A ↔ RawSignal g k X₀ H ψ φ := by
  constructor
  · intro q
    obtain ⟨i,u⟩ := A.spectral.detect one_pos (excited_iff.mp q)
    refine ⟨i,(v.step i 0).positive.mp ?_⟩
    norm_num [Mixed.step,sub_pos] at u ⊢
    exact u
  rintro ⟨i,δ,p,q⟩
  refine ⟨_,P_center (origin A i),?_⟩
  have y := v.lower q
  by_contra! a
  rw [le_antisymm a (norm_nonneg _)] at y
  nlinarith

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
