import StripCutWordBandEventSquarePanel
/-! At equal total length, the two-copy expectation is between the square of the one-copy mean and its one-copy second moment. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

open Matrix

def approxMark (β : ℝ) (k : ℤ) (j : ℕ) (u : SliceTest A B) (m n : ℕ) :=
  (approxWord β k j (single A B u) (blank A B 0) m n).re

lemma trace_mass (H : Panel) (m n : ℕ) :
    pairing H (m+1) (n+1) H.T H.T = (H.T^size 0 (m+1) (n+1)).trace.re := by
  have h := cross_blank (H := H) H.T m n 0
  rw [pow_one,H.positive.1.eq,← pow_succ,
    show m+n+0+3+1=size 0 (m+1) (n+1) by unfold size; omega] at h
  rw [pairing,h]

theorem finite_sandwich (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : SliceTest A B) (m n : ℕ) :
    let a := approxMark β k j u m n
    let b := (approxWord β k j (single A B u) (single A B u) m n).re
    let c := approxMark β k j (u.mul u) m n
    a^2 ≤ b ∧ b ≤ c ∧ c ≤ a := by
  obtain ⟨H,e,P,b,h,y,l,t⟩ := squares p k A B j
  let Z := (H.T^size 0 (m+1) (n+1)).trace.re
  have z : 0 < Z := by
    unfold Z
    rw [e _ (size_pos _ _ _),Complex.ofReal_re]
    exact signed_pos p _ _ _
  have eq (x v : SliceTest A B) :
      (approxWord β k j (single A B x) (single A B v) m n).re =
      pairing H (m+1) (n+1) (P x) (P v) / Z := by
    unfold Z
    rw [approxWord,← t,e _ (size_pos _ _ _),Complex.ofReal_re,pairing]
    by_cases q : k < 0 <;> simp [orient,q,div_eq_mul_inv,← Complex.ofReal_inv]
  have mark (x : SliceTest A B) : approxMark β k j x m n =
      pairing H (m+1) (n+1) (P x) H.T / Z := by
    change (approxWord β k j (single A B x) (single A B .empty) m n).re = _
    rw [eq,b]
  have col (x : SliceTest A B) : pairing H (m+1) (n+1) (P x) H.T =
      (H.T^(m+n+3) * P x).trace.re := by
    have q := cross_blank (H := H) (P x) m n 0
    rw [pow_one,add_zero,(h x).1.eq] at q
    rw [pairing,q]
  dsimp only
  rw [mark,eq,mark]
  refine ⟨normalized_sq z (capped _ _ _ _ _ z (trace_mass H m n).le),?_⟩
  rw [col,col]
  have q := trace_pair (H.positive.pow (m+n+3)) (l u)
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at q
  exact ⟨div_le_div_of_nonneg_right ((y u).upper (h u).1 m n) z.le,
    div_le_div_of_nonneg_right (sub_nonneg.mp q) z.le⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
