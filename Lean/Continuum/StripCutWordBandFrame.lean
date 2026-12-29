import StripCutWordBandBounds
/-! A common positive trace realizes the four readings for any word at any polynomial degree. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

structure Frame (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (H : Panel) (P : WilsonSlice.Mat H.J) : Prop where
  read : Reads H β k A B j
  match_word : ∀ m n, reflected H P (m+1) (n+1) =
    measuredCharge β j k.natAbs (wordMask u u m n)

lemma frame_exists (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) :
    ∃ H : Panel, ∃ P : WilsonSlice.Mat H.J, Frame β k j u H P := by
  obtain ⟨H,e,Q,_,y⟩ := realize_words p k A B j
  exact ⟨H,chain Q d u,e,y d u u⟩

def den (H : Panel) (d m n s : ℕ) := (H.T ^ size d (m+3*s+1) (n+1)).trace.re

def poly (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (m n s x y : ℕ) :=
  (approxWord β k j u u (m+x*s) (n+y*s)).re

lemma Frame.pos (e : Frame β k j u H P) (p : 0 ≤ β) (m n s : ℕ) :
    0 < den H d m n s := by
  rw [den,e.read _ (size_pos _ _ _),Complex.ofReal_re]
  exact signed_pos p _ _ _

theorem Frame.moment (e : Frame β k j u H P) (m n s x y : ℕ) (h : x+y=3) :
    poly β k j u m n s x y = total H P m n s (mixPower x y) / den H d m n s := by
  have q : size d (m+3*s+1) (n+1) = size d (m+x*s+1) (n+y*s+1) := by
    unfold size
    rw [← h,add_mul]
    ring
  rw [poly,approxWord,← e.match_word,den,q,e.read _ (size_pos _ _ _),Complex.ofReal_re,
    reflected_real,← Complex.ofReal_div,orient_real,Complex.ofReal_re,Band.moment]
  rfl

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
