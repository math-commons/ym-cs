import LoopMarkedGrain

/-!
# Clipped quadratic response with a distinguished class and an arbitrary inherited background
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
variable [LinearOrder (ι ⊕ Fin 1)] [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
    (rv : Row V P) (rw : Distributed W P) (ru : Target U P)
    (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) (hz : ∀ a, ‖z a‖ ≤ 1)



def quadratic (k : ℂ) :=
  partition (P.δ/P.t) (fun X =>
    k * grain U P z 2 X + (grain V P v 1 X + grain W P w 1 X) * (k * grain U P z 1 X) +
      (k * grain U P z 1 X)^2 / 2)

omit [LinearOrder ι] [Countable α] [Countable β] [Countable γ] in
lemma off_constant (k : ℂ) :
    High.moment (augmented V W U) (twice P s) (multiplyTarget v w z k) volume (missing (right 0)) =
      High.moment (augmented V W U) (twice P s) (multiplyTarget v w z 0) volume (missing (right 0)) := by
  simp only [High.moment,High.second,mixed_low]

include rv rw ru hv hw hz

theorem actual_cross (k : ℂ) (hk : ‖k‖ ≤ 1) :
    High.low (augmented V W U) (twice P s) (multiplyTarget v w z k) volume univ (right 0) -
      High.low (augmented V W U) (twice P s) (multiplyTarget v w z 0) volume univ (right 0) =
        quadratic V W U P v w z k := by
  let L := augmented V W U
  let Q := twice P s
  let R := multiplyTarget v w z
  let ν := YMCS.Conditioned.product (ι:=ι ⊕ Fin 1) (volume : Measure Colour.Triple) (P.δ/P.t)
  have r := augmented_row V W U P s rv rw ru
  have t := (YMCS.CountableRows.ratio (label L) Q volume Slice.triple_dim
    (Occurrence.retain L Q r) (mem_univ (right 0))).1
  have h (j : ℂ) (hj : ‖j‖ ≤ 1) : Integrable (High.second L Q (R j) univ) ν := by
    have b : ∀ a, ‖R j a‖ ≤ 1 :=
      mix_disk v w (fun a => j*z a) hv hw (fun i =>
        (norm_mul_le _ _).trans (mul_le_one₀ hj (norm_nonneg _) (hz i)))
    exact (High.second_moment L Q _ b volume r _ t).1
  have oz := off_constant V W U P s v w z k
  unfold missing at oz
  rw [High.low,High.low,oz,sub_sub_sub_cancel_right]
  unfold High.moment quadratic partition
  refine (integral_sub (h k hk) (h 0 (by simp))).symm.trans ?_
  conv_rhs => rw [← mode_project (High.cap_pos P) (left (n:=1)) _]
  apply integral_congr_ae
  filter_upwards with X
  dsimp only [High.second,L,Q,R]
  simp only [mixed_high V W U P s v w z rv rw ru hv hw hz k hk,
    mixed_high V W U P s v w z rv rw ru hv hw hz 0 (by simp)]
  ring

#print axioms off_constant
#print axioms actual_cross
end YMCS.Torus.WilsonLoop.Marked
