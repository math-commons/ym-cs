import CloverShellOpStackCost
/-! The scalar torus limit bounds the cost of decoupling a whole strip uniformly over its occupancy and the test values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

variable (S A B : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

lemma zero_arm (p : 0 < δ) (L : Period) (q : Mesh 1) :
    (commonArm 0 L p).len q = 2*blocks δ q := by
  simp [commonArm,span]

lemma arm_quotient (p : 0 < δ) :
    Tendsto (fun q => (S.len q:ℝ) / ((2*blocks δ q:ℕ):ℝ)) (approach thermalNode L)
      (𝓝 (S.size/(2*δ))) := by
  have h := S.reaches.div ((block_length (r:=id) (spacing L) p).const_mul 2) (by positivity)
  refine h.congr fun q => ?_
  have u := blocks_pos δ q
  have v := q.pos
  simp only [Pi.div_apply,id_eq,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem admits_arm (p : 0 < δ) (k : ℤ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      Admits (beta 1 q.a) k (A.len q) (B.len q) (S.len q) r (blocks δ q) C := by
  obtain ⟨a,t⟩ := arm_limit S (commonArm r L p) A B (spacing L) k
  obtain ⟨b,u⟩ := arm_limit S (commonArm 0 L p) A B (spacing L) k
  let c := S.size/(2*δ) * (|a|+|b|)
  have g := (arm_quotient S p).mul (t.abs.add u.abs)
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [g.eventually (gt_mem_nhds ((le_abs_self c).trans_lt (lt_add_one _)))]
    with q v x e
  have w := blocks_pos δ q
  refine (stack_cost x e).trans ?_
  rw [← div_le_iff₀' (by positivity),mul_div_right_comm]
  simp only [zero_arm] at v
  exact le_of_lt v

end Unpaired

end YMCS.Marked.Shell
end
