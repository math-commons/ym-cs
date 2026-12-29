import LoopMarkedFirstRow
import LoopMarkedGrain

/-!
# Vanishing of all sources below the first changed physical order
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open scoped YMCS.AbsoluteSeries
open YMCS.Occurrence YMCS.TagStep
open YMCS.Marked.XJ.Match.Compatible
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable [LinearOrder (ι ⊕ Fin 1)] [Fintype ι]
    (s : Spare P) (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
    (rv : Row V P) (rw : Distributed W P) (ru : Target U P)
    (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) (hz : ∀ a, ‖z a‖ ≤ 1)




variable {n : ℕ}

def Quiet (n : ℕ) : Prop :=
  ∀ X ∈ Gibbs.box ι (P.δ/P.t), ∀ j < n, grain U P z j X = 0

lemma quiet_off (k : ℂ) (n : ℕ) :
    High.SameBelow (augmented V W U) (twice P s) (multiplyTarget v w z k)
      (multiplyTarget v w z 0) volume (univ.erase (right 0)) n := by
  unfold High.SameBelow
  filter_upwards with X j _
  have h := mixed_low V W U P s v w z k j X
  have g := mixed_low V W U P s v w z 0 j X
  unfold missing at h g
  convert h.trans g.symm using 3

include rv rw ru hv hw hz
theorem quiet_on (k : ℂ) (hk : ‖k‖ ≤ 1) (quiet : Quiet U P z n) :
    High.SameBelow (augmented V W U) (twice P s) (multiplyTarget v w z k)
      (multiplyTarget v w z 0) volume univ n := by
  refine (Gibbs.cube (I:=ι ⊕ Fin 1) (volume : Measure Colour.Triple)
    (High.cap_pos P)).full.mono ?_
  intro X hX j hj
  have b : X ∘ left ∈ Gibbs.box ι (P.δ/P.t) := fun i => hX (left i)
  rw [mixed_high V W U P s v w z rv rw ru hv hw hz k hk,
    mixed_high V W U P s v w z rv rw ru hv hw hz 0 (by simp),quiet _ b j hj,mul_zero,mul_zero]

theorem quiet_term (k : ℂ) (hk : ‖k‖ ≤ 1) (n : ℕ) :
    High.integralChange (augmented V W U) (twice P s) (multiplyTarget v w z k)
      (multiplyTarget v w z 0) volume univ n =
      k * partition (P.δ/P.t) (grain U P z n) := by
  unfold High.integralChange partition
  rw [← mode_project (High.cap_pos P) (left (n:=1)) (grain U P z n),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [mixed_high V W U P s v w z rv rw ru hv hw hz k hk,
    mixed_high V W U P s v w z rv rw ru hv hw hz 0 (by simp)]
  ring

#print axioms quiet_off
#print axioms quiet_on
#print axioms quiet_term
end YMCS.Torus.WilsonLoop.Marked
