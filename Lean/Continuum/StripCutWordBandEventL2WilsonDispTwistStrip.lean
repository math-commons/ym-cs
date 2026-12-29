import StripCutWordBandEventL2WilsonDispTwistMobile
import StripCutWordBandEventL2WilsonDispTwistDominate
import StripCutWordBandEventL2WilsonDispTwistZero
/-! A quantitative Haar estimate for every translated thin dyadic rectangle, under the actual periodic zero-level probability. -/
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
variable {l : ℕ} (e : (N 2).val = l+1) (t : Fin (l+1)) (x : Plane.Base N) (o : Fin 2)

lemma slice_map_cont : Continuous (fun U : Field N => links e U t) :=
  continuous_pi fun _ => continuous_apply _

theorem strip_domination (z : ∀ i, 1 < (N i).val) (q : 2^j < (N (Rectangle.across o).castSucc).val)
    (g : 0 ≤ β) (s : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ)) (n : ℕ) :
    price K * (mass β (fun U => profile n (stripLoop x o (2^j) (links e U t))) /
      (∫ U, Torus.gauge β U ∂prior N)) ≤ response Torus.haar n := by
  let L := fun U => basedStrip x o (2^j) (links e U t)
  have h : Continuous L := (based_cont x o _).comp (slice_map_cont e t)
  have f : (fun U => profile n (stripLoop x o (2^j) (links e U t))) = profile n ∘ L := by
    funext U
    simp only [comp_apply,L,profile,based_trace]
  rw [f,← mul_div_assoc,div_le_iff₀ (z_pos N β)]
  exact dominate (row_straight e t x _ q z) g s r h (strip_mobile e t x o z q)
    (profile_cont n) (fun _ => (exp_pos _).le)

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
