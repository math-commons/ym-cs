import LayerPass
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))

namespace Leg
variable (z : Leg l M)

lemma time_commutes (u : ℝ) :
    Commute z.D (interp z.pivot (z.longitudinal U) (z.wide U) u) := by
  rw [alternate]
  have a : Commute z.D (u • (1-z.pivot)) := by
    change z.D * _ = _ * z.D
    rw [mul_smul_comm,smul_mul_assoc,((Commute.one_right _).sub_right z.nested).eq]
  exact ((Commute.one_right _).sub_right (z.active U).1).add_right
    ((z.nested.add_right a).mul_right (z.commutes U))

lemma flat_interval {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec (fine l M)) :
    let F := interp z.pivot (z.longitudinal 1) (z.wide 1) u
    ‖x‖ ≤ 4*(l.val:ℝ)*‖act F x‖ ∧ ‖act F x‖ ≤ 5*‖x‖ := by
  simpa only [pivot,longitudinal,wide,stride,pow_one] using
    layer_interval (l := l) z.ij z.ik z.jk z.r z.t v x

lemma high {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) :
    ‖z.atTime 1 u‖ ≤ 5 :=
  pad_upper z.idle_cut (z.time_commutes 1 u) (fun x => (z.flat_interval v x).2)

lemma low {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec (fine l M)) :
    ‖x‖ ≤ 4*(l.val:ℝ)*‖act (z.atTime 1 u) x‖ :=
  pad_lower z.idle_cut (z.time_commutes 1 u)
    (by linarith [show (1:ℝ) ≤ l.val by exact_mod_cast l.property])
    (fun x => (z.flat_interval v x).1) x
end Leg
end
end YMCS.Torus.WilsonFree.Layers
