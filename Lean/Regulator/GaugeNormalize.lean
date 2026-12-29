import GaugeLocal
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

lemma lin_pair [Fintype I] (A : I → SU) (a : I → ℝ) :
    pairQ (pair (lin A a)) = lin A a := by
  rw [lin,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (fun z : Block => a i • z) (pair_recovers (A i))

lemma gauge_edge {g : Frames M} {v : Site M → Block}
    (p : ∀ x, v x = ‖v x‖ • (g x).val) (b : ∀ x, δ ≤ ‖v x‖)
    (x : Site M) (i : Axis) :
    δ * op.d (rotate g U (x,i)) 1 ≤
      2 * ‖v x * (U (x,i)).val - v (Torus.step x i)‖ := by
  have q : v x * (U (x,i)).val =
      ‖v x * (U (x,i)).val‖ • (g x * U (x,i)).val := by
    rw [remove_right]
    conv_lhs => rw [p x,smul_mul_assoc]
    rfl
  have t := normalize_bound q (p (Torus.step x i))
  rw [remove_right] at t
  rw [← op.right (g (Torus.step x i)),one_mul,rotate,mul_assoc,inv_mul_cancel,mul_one]
  exact (mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)).trans t

include P in
theorem Grid.gauge (D : 0 < δ) (a : Patch 4 δ s)
    (o : (132*(h:ℝ))^2 * √(2*r) ≤ s)
    (e : 8*(66*h * √(2*r) + 1/(h:ℝ)) < δ*t) :
    SmallFrames t r M := by
  intro W f
  obtain ⟨G,z⟩ := a (P.atlas W) (P.overlap W f o)
  have b (x : Site M) : δ ≤ ‖P.mix W G x‖ := z x _ (P.full x)
  choose g j using fun x => normalize (lin_pair _ _) (D.trans_le (b x))
  refine ⟨g,?_⟩
  rintro ⟨x,i⟩
  apply lt_of_mul_lt_mul_left _ D.le
  have k := gauge_edge W (v := P.mix W G) j b x i
  exact k.trans_lt (by linarith only [P.mixed_edge W G f x i,e])

end
end YMCS.Torus.GaugeCover
