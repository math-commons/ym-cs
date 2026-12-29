import SU5TransferGrid
/-! Both shortening the rectangle and paying the absolute mass cost o(1) per copy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.Unpaired
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}


variable {r : Mesh 1 → ℕ} {δ : ℝ}

lemma moving_expense (k : ℤ) (h : L ∈ sizes) (w : narrow L r) (p : 0 < δ) :
    Tendsto (fun o : Mesh 1 =>
      expense (beta 1 o.a) k (o.sides 2).val (o.sides 0).val (o.sides 1).val
        (r o) (copies δ r o) / (((2*copies δ r o:ℕ):ℝ)^3))
      (approach thermalNode L) (𝓝 0) := by
  let U := movingArm w p
  let S := physicalArm h 2
  let A := physicalArm h 0
  let B := physicalArm h 1
  obtain ⟨_,x⟩ := arm_limit S U U U (spacing L) k
  obtain ⟨_,y⟩ := arm_limit A U S U (spacing L) k
  obtain ⟨_,z⟩ := arm_limit B U A S (spacing L) k
  have t := moving_reciprocal w p
  have a := (((x.mul t).add y).mul t |>.add z).mul t
  simp only [mul_zero,zero_add] at a
  refine a.congr fun o => ?_
  have q := copies_pos δ r o
  dsimp only [expense,U,S,A,B,movingArm,physicalArm,id_eq]
  have g : 0 < ((2*copies δ r o:ℕ):ℝ) := by positivity
  field_simp
  ring

lemma moving_mass (k : ℤ) (w : narrow L r) (p : 0 < δ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ f : Probe,
      readout (beta 1 o.a) k (board (r o) (copies δ r o)) f ≤
        Real.exp (((2*copies δ r o:ℕ):ℝ)^3 * ε) := by
  let U := movingArm w p
  obtain ⟨A,R,v⟩ := mesh_mass k (rect_pos U U U) (rect_limit U U U (spacing L))
  have a := ((moving_reciprocal w p).pow 3).const_mul A
  have b := (show Tendsto _ _ _ from w).const_mul (R / 16)
  have t := a.add b
  rw [show (0:ℝ)^3 = 0 by norm_num,mul_zero,mul_zero,add_zero] at t
  filter_upwards [v,t.eventually (gt_mem_nhds e)] with o u d f
  let i := copies δ r o
  have g : 0 < i := copies_pos δ r o
  have m : 0 < ((2*i:ℕ):ℝ)^3 := by positivity
  have c : readout (beta 1 o.a) k (board (r o) i) f ≤ Real.exp
      (A + R * (Forest.count (board (r o) i) / (beta 1 o.a)^3) * beta 1 o.a) := u f
  refine c.trans (Real.exp_le_exp.mpr ?_)
  rw [board_volume _ g,mul_comm _ ε,← div_le_iff₀ m]
  refine le_trans (le_of_eq ?_) d.le
  have j := o.pos
  change (A + R * ((((2*i:ℕ):ℝ)^3 * ((r o:ℝ)+1)^3) / (beta 1 o.a)^3) * beta 1 o.a) /
      ((2*i:ℕ):ℝ)^3 = A * (1 / ((2*i:ℕ):ℝ))^3 + R / 16 * (o.a^2 * ((r o:ℝ)+1)^3)
  rw [beta,mul_one]
  field_simp
  ring

end YMCS.Marked.Shell.Unpaired
end
