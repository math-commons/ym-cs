import StripCutWordBandCaps
/-! An arbitrary second probe of matching width measures a linear functional of the first commutator on the same signed frame. -/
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

variable {Q : WilsonSlice.Mat H.J} {v : Word A B d}

def mixedEdge (β : ℝ) (k : ℤ) (j : ℕ) (u v : Word A B d) (m s t : ℕ) :=
  (approxWord β k j u v (m+(4*s-1-t)) t).re

def Joint (β : ℝ) (k : ℤ) (j : ℕ) (u v : Word A B d) (H : Panel)
    (P Q : WilsonSlice.Mat H.J) :=
  ∀ m n, cross H P Q (m+1) (n+1) = measuredCharge β j k.natAbs (wordMask u v m n)

lemma joint_exists (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : Word A B d) :
    ∃ H : Panel, ∃ P Q : WilsonSlice.Mat H.J, Frame β k j u H P ∧
      Frame β k j v H Q ∧ Joint β k j u v H P Q := by
  obtain ⟨H,e,U,_,y⟩ := realize_words p k A B j
  exact ⟨H,chain U d u,chain U d v,⟨e,y d u u⟩,⟨e,y d v v⟩,y d u v⟩

lemma Joint.edge (e : Joint β k j u v H P Q) (w : Frame β k j u H P)
    (m : ℕ) {t : ℕ} (a : t ≤ 4*s-1) (r : 0 < s) :
    mixedEdge β k j u v m s t =
      pairing H (m+(4*s-1-t)+1) (t+1) P Q / den H d m (s-1) s := by
  have b : size d (m+3*s+1) (s-1+1) = size d (m+(4*s-1-t)+1) (t+1) := by
    unfold size
    omega
  rw [mixedEdge,approxWord,← e,den,b,w.read _ (size_pos _ _ _),Complex.ofReal_re,pairing]
  by_cases q : k < 0 <;> simp [orient,q,div_eq_mul_inv,← Complex.ofReal_inv]

lemma Joint.test (e : Joint β k j u v H P Q) (w : Frame β k j u H P)
    (m : ℕ) (r : 0 < s) :
    speed s (mixedEdge β k j u v m s) =
      pairing H (m+2*s) (2*s-1) (pulse H P s) (H.T^1*Q) / den H d m (s-1) s := by
  rw [speed,e.edge w m (by omega : 2*s-1 ≤ 4*s-1) r,
    e.edge w m (by omega : 2*s ≤ 4*s-1) r,← sub_div,← mul_div_assoc,
    pairing_left,pairing_symm H (pulse H P s),pulse,pairing_scale,pairing_comm,
    pairing_symm H Q P,pairing_symm H Q P]
  rw [show m+(4*s-1-2*s)+1=m+2*s by omega,show 2*s+1=2*s-1+1+1 by omega,
    show m+(4*s-1-(2*s-1))+1=m+2*s+1 by omega]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
