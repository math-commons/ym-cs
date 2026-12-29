import StripCutWordBandEventMarginal
/-! The fully empty comparison word has zero signed response at any width on the exact regulator. -/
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
def blank (A B d : ℕ) : Word A B d := fun _ => .empty

lemma blank_chain {P : SliceTest A B → WilsonSlice.Mat H.J} (e : P .empty = H.T)
    (d : ℕ) : chain P d (blank A B d) = H.T^(d+1) := by
  induction d with
  | zero => simp [blank,chain,e]
  | succ d ih =>
    rw [chain,pow_succ H.T (d+1)]
    change chain P d (blank A B d)*P .empty = _
    rw [ih,e]

lemma cross_blank (P : WilsonSlice.Mat H.J) (m n d : ℕ) :
    cross H P (H.T^(d+1)) (m+1) (n+1) = (H.T^(m+n+d+3)*Pᴴ).trace := by
  rw [cross,Matrix.mul_assoc _ (H.T^(n+1)),trace_mul_comm _ (H.T^(n+1)*_),
    ← Matrix.mul_assoc,← pow_add,← pow_add,show n+1+(d+1)+(m+1)=m+n+d+3 by omega]

lemma blank_eq (p : 0 ≤ β) (k : ℤ) (u : Word A B d) {l a : ℕ} (h : m+n=l+a) :
    entryWord β k u (blank A B d) m n = entryWord β k u (blank A B d) l a := by
  have e (j : ℕ) : approxWord β k j u (blank A B d) m n =
      approxWord β k j u (blank A B d) l a := by
    obtain ⟨H,_,Q,b,y⟩ := full_words p k A B j
    rw [approxWord,approxWord,← y,← y,blank_chain b,cross_blank,cross_blank,h,
      show size d (m+1) (n+1)=size d (l+1) (a+1) by unfold size; omega]
  exact tendsto_nhds_unique ((word_limit p k u (blank A B d) m n).congr' (.of_forall e))
    (word_limit p k u (blank A B d) l a)

lemma blank_zero (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m r : ℕ) (z : 0 < s) :
    slopeAt β k u m s r (blank A B d) = 0 := by
  rw [slopeAt,speed,compareAt,compareAt,blank_eq p k u
    (show m+(4*s-1-(2*s-1))+(2*r*s+(2*s-1))=m+(4*s-1-2*s)+(2*r*s+2*s) by omega),
    sub_self,mul_zero]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
