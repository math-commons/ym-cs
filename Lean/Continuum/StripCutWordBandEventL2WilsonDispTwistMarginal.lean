import StripCutWordBandEventL2WilsonDispTwistSlice
/-! The uniform comparison descends to the same zero-level real marginal used for the signed-slope estimates. -/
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
variable {A : ℕ}

def mask (x : Plane.Base N) (o : Fin 2) (d r : ℕ) : Mask (Links N) where
  f X := profile r (stripLoop x o d X)
  meas := ((profile_cont _).comp (strip_cont _ _ _)).measurable
  pos _ := (exp_pos _).le
  hi _ := profile_le _ _

lemma rewalk (s : ℕ) (X : Links (dim s A A)) (x : Plane.Base (dim 1 A A))
    (o : Fin 2) (d : ℕ) :
    walk (N:=dim 1 A A) X o x d = walk (N:=dim s A A) X o x d := by
  induction d with
  | zero => rfl
  | succ d h =>
    rw [walk,walk,h]
    rfl

lemma remask (s : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (d r : ℕ)
    (X : Links (dim s A A)) :
    (mask (N:=dim 1 A A) x o d r).f X =
    profile r (stripLoop (N:=dim s A A) x o d X) := by
  simp only [mask,stripLoop,loop,advance_x,advance_y,rewalk (A:=A) s]
  rfl

set_option maxHeartbeats 450000 in
theorem law_bound (g : 0 ≤ β) (s : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ))
    (u : 2^j < A) (m n : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (d : ℕ) :
    price K * response ((law β 0 A A m n).map (stripLoop x o (2^j))) d ≤
      response Torus.haar d := by
  let N := dim (size 0 (m+1) (n+1)) A A
  have y : 1 < A := lt_of_le_of_lt (Nat.one_le_pow j 2 (by decide)) u
  have h : 2^j < (N (Rectangle.across o).castSucc).val := by
    fin_cases o <;> exact u.trans_le (le_max_right 1 A)
  have z : ∀ i, 1 < (N i).val := by
    intro i
    fin_cases i
    · exact y.trans_le (le_max_right 1 A)
    · exact y.trans_le (le_max_right 1 A)
    exact lt_of_lt_of_le (show 1 < size 0 (m+1) (n+1) by unfold size; omega) (le_max_right 1 _)
  rw [response,integral_map (strip_cont _ _ _).measurable.aemeasurable
    (profile_cont _).aestronglyMeasurable]
  change price K * (∫ X, (mask x o (2^j) d).f X ∂law β 0 A A m n) ≤ _
  rw [slice_law g]
  simp only [remask (A:=A) (size 0 (m+1) (n+1))]
  exact strip_domination (N:=N) (stamp A A m n) (level m n) x o z h g s r d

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
