import GibbsSeries
import TiltIntegral
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}

structure Room (P : Parameters) : Prop where
  tilt : 6*P.t < P.u
  room : 6*(P.C*P.δ/P.r) ≤ 1/4

def Room.more (r : Room P) : Parameters where
  t := P.t
  r := P.r
  u := P.u/6
  δ := P.δ
  C := 6*P.C
  tp := P.tp
  rp := P.rp
  tu := (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr (by linarith [r.tilt])
  td := P.td
  hc := by linarith [P.hc]
  tiny := by convert P.tiny using 1; ring
  ball := by convert r.room using 1; ring

lemma Room.slack (r : Room P) : r.more.t < r.more.u := by
  change P.t < P.u/6
  linarith [r.tilt]

def amplified (V : Input ι α E ℂ) : Input ι α E ℂ :=
  { V with coeff := fun a => 6 * V.coeff a }

lemma amplified_row [LinearOrder ι] (r : Room P) (t : CountableRows.Row V P) :
    CountableRows.Row (amplified V) r.more := by
  intro F i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (t F i) (show (0:ℝ) ≤ 6 by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [amplified,Input.charge,Room.more,norm_mul]
  norm_num
  ring

end TiltDisk
end YMCS.SignedCover
end
