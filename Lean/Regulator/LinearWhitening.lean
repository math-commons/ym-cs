import WhiteningRows
import MovingWilson

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)

abbrev Slot (l : ℕ+) (M : Shape) := Free l M × Axis
abbrev HighSeries (l : ℕ+) (M : Shape) := A (Slot l M →₀ ℕ)

def markAt (l : ℕ+) (M : Shape) (j : Slot l M) := locate j.1.val.1
def unitAxis (c : Axis) : Colour.Triple := PiLp.single 2 c 1
def pulse (j : Free l M) (c : Axis) : Space2 l M := PiLp.single 2 j (unitAxis c)
def wave (u : Slot l M → ℝ) : Modes l M := fun j => WithLp.toLp 2 (fun c => u (j,c))

lemma axis_norm (c : Axis) : ‖unitAxis c‖ = 1 := by rw [unitAxis,PiLp.norm_single,norm_one]

lemma superpose (u : Slot l M → ℝ) :
    (∑ c, ∑ j, u (j,c) • pulse j c : Space2 l M) = WithLp.toLp 2 (wave u) := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i)
  change p (∑ c, ∑ j, u (j,c) • pulse j c) = u (i,k)
  simp only [map_sum,map_smul]
  have a (c : Axis) : (∑ j, u (j,c) • p (pulse j c)) = u (i,c) * (unitAxis c k) := by
    rw [sum_eq_single i]
    · simp [p,pulse]
    · intro j _ e
      simp [p,pulse,Ne.symm e]
    · simp
  simp only [a]
  simp [unitAxis,PiLp.single_apply]

lemma components (u : Slot l M → ℝ) (z : ℝ) (i : Free l M) (a : Axis) :
    offset W z (wave u) i a =
      ∑ c, ∑ j, u (j,c) * (z * column W i j (unitAxis c) a) := by
  rw [offset,← superpose]
  let p := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) a).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i)
  change p (z • _) = _
  simp only [map_smul,map_sum,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def whitened (z : ℝ) (i : Free l M) (a : Axis) : HighSeries l M :=
  ∑ c, ∑ j, letter (j,c) (↑(z * column W i j (unitAxis c) a))

def highInput (z : ℝ) : Input (fine l M) (Slot l M) :=
  fun e a => if h : marked l M e then 0 else whitened W z ⟨e,h⟩ a

lemma eval_high (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1) (z : ℝ) (e : Edge l M) (a : Axis) :
    evaluate (unitPoint u h) (highInput W z e a) = ↑(fill (offset W z (wave u)) e a) := by
  rw [highInput,fill]
  split
  · simp
  · simp only [whitened,map_sum,letter_eval,components,Complex.ofReal_sum,Complex.ofReal_mul]


end
end YMCS.Torus.Vacuum.Slice
