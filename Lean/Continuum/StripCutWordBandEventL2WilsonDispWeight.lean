import StripCutWordBandEventL2WilsonDispOnce
import StripCutWordBandEventL2WilsonDispReplace
/-! For a singly used edge the independent finite sum can be replaced exactly by a normalized group element and a real amplitude. -/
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

open Function
variable [DecidableEq I] {e : I} {L : (I → SU) → SU}

def select (B : I → J → SU) (s : I → J) : I → SU := fun i => B i (s i)

omit [Fintype J] in
lemma update_choice (B : I → J → SU) (s : I → J) (j : J) :
    select B (update s e j) = update (select B s) e (B e j) := by
  funext i
  by_cases q : i = e <;> simp [select,q]

omit [Fintype J] in
lemma update_bank (B : I → J → SU) (s : I → J) (G : SU) :
    select (update B e (fun _ => G)) s = update (select B s) e G := by
  funext i
  by_cases q : i = e <;> simp [select,q]

lemma one_step (a : Once L e) (X : I → SU) {U : J → SU} {G : SU} {k : ℝ}
    (h : average U = k • G.val) :
    mean (fun j => halfTrace (L (update X e (U j)))) = k * halfTrace (L (update X e G)) := by
  obtain ⟨A,B,q⟩ := a X
  rcases q with q|q
  · simp only [q,forward h]
  · simp only [q,backward h]

variable [Fintype I]

def weight (L : (I → SU) → SU) (B : I → J → SU) :=
  mean (fun s => halfTrace (L (select B s)))

theorem extract [Nonempty J] (a : Once L e) (B : I → J → SU)
    {G : SU} {k : ℝ} (h : average (B e) = k • G.val) :
    weight L B = k * weight L (update B e (fun _ => G)) := by
  unfold weight
  rw [resample e (fun s => halfTrace (L (select B s)))]
  simp only [update_choice,one_step a _ h,mean_left,update_bank]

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
