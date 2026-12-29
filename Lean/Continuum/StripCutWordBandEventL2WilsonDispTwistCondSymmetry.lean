import StripCutWordBandEventL2WilsonDispTwistCondTurn
/-! Based loop marginals are invariant under conjugation at every level. -/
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
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Conditional
variable {k : ℤ}

variable {A B : ℕ} {q : SliceSpace A B → SU} {x : Plane.Base (dim 1 A B)}

def turn (g a : SU) := g*a*g⁻¹

lemma turn_meas (g : SU) : Measurable (turn g) := by unfold turn; fun_prop

lemma unturn (g : SU) (S : Set SU) : turn g ⁻¹' (turn g⁻¹ ⁻¹' S) = S := by
  ext a
  simp only [Set.mem_preimage,turn,inv_inv]
  rw [show g⁻¹*(g*a*g⁻¹)*g = a by group]

def Central (μ : Measure SU) :=
  ∀ g, MeasurePreserving (turn g) μ μ

theorem central (p : 0 ≤ β) (k : ℤ) (m n : ℕ)
    (h : Measurable q) (b : Based x q) : Central (marginal β k m n q) := by
  intro g
  let G : Line (dim 1 A B) := fun _ => g
  have v := turn_law p k m n G
  refine ⟨turn_meas _,?_⟩
  have e : turn g ∘ q = q ∘ spin (dim 1 A B) G := funext fun a => (b G a).symm
  rw [marginal,Measure.map_map (turn_meas _) h,e,← Measure.map_map h v.measurable,v.map_eq]

lemma strip_based (a : Plane.Base N) (o : Fin 2) (l : ℕ) : Based a (stripLoop a o l) := by
  intro g X
  simp only [stripLoop]
  split <;> exact loop_gauge _ _ _ _ _

end Conditional

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
