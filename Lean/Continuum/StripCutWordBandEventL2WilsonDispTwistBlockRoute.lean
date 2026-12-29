import StripCutWordBandEventL2WilsonDispTwistBlockIdentity
/-! The bend converts the field observation into a left multiplication at the selected physical cut. -/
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
namespace Block
variable {k : ℤ}

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

def rail (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) :=
  row (N:=Conditional.box A A m l) (stamp A A m l) (level m l) x (Rectangle.across o)

def loopAt (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (d : ℕ) :=
  Conditional.readout m l (basedStrip x o d)

lemma loopAt_cont (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (d : ℕ) :
    Continuous (loopAt A m l x o d) :=
  (based_cont _ _ _).comp (slice_cont _ _ _ _)

lemma route (m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (q : 2^j < A) :
    Straight (rail A m l x o) (2^j) (Rectangle.across o).castSucc ∧
    mobile (rail A m l x o) (2^j) (loopAt A m l x o (2^j)) := by
  let N := Conditional.box A A m l
  have y : 1 < A := lt_of_le_of_lt (Nat.one_le_pow j 2 (by decide)) q
  have h : 2^j < (N (Rectangle.across o).castSucc).val := by
    fin_cases o <;> exact q.trans_le (le_max_right 1 A)
  have z : ∀ i, 1 < (N i).val := by
    intro i
    fin_cases i
    · exact y.trans_le (le_max_right 1 A)
    · exact y.trans_le (le_max_right 1 A)
    exact lt_of_lt_of_le (show 1 < size 0 (m+1) (l+1) by unfold size; omega) (le_max_right 1 _)
  have e : loopAt A m l x o (2^j) = fun U =>
      basedStrip (N:=N) x o (2^j) (atSlice A A m l U) := by
    funext U
    simp only [loopAt,Conditional.readout,comp_apply,basedStrip,loop,advance_x,advance_y,
      rewalk (A:=A) (size 0 (m+1) (l+1))]
    rfl
  rw [e]
  exact ⟨row_straight _ _ _ _ h z,strip_mobile _ _ _ _ z h⟩

end Block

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
