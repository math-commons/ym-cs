import StripCutWordBandEventCentered
/-! Identify the one-point functional with the true real spatial-link marginal of the signed law. -/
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

lemma swap_real (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m n : ℕ) :
    (entryWord β k u v m n).re = (entryWord β k v u m n).re := by
  have e (j : ℕ) : (approxWord β k j u v m n).re = (approxWord β k j v u m n).re := by
    obtain ⟨H,_,P,_,h⟩ := realize_words p k A B j
    have q := pairing_symm H (chain P d u) (chain P d v) (m+1) (n+1)
    unfold pairing at q
    rw [approxWord,approxWord,← h,← h]
    by_cases a : k < 0 <;> simp [orient,a,div_eq_mul_inv,← Complex.ofReal_inv,q]
  have t (a b : Word A B d) : Tendsto (fun j => (approxWord β k j a b m n).re)
      atTop (𝓝 (entryWord β k a b m n).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k a b m n)
  exact tendsto_nhds_unique ((t u v).congr' (.of_forall e)) (t v u)

def reference (β : ℝ) (k : ℤ) (A B m n : ℕ) :=
  onSlot (blank A B 0) (blank A B 0) 0 m n β k

theorem ref_represents (p : 0 ≤ β) (k : ℤ) (A B m n : ℕ) :
    Represents (fun f => marked β k f m n) (reference β k A B m n) := by
  apply (slot_represents p k (blank A B 0) (blank A B 0) 0 m n).congr
  intro f
  have e : Function.update (blank A B 0) 0 f = single A B f := by
    funext i
    rw [show i=0 by omega,Function.update_self]
    rfl
  rw [e,marked,swap_real p]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
