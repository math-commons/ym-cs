import SignedFiveGapCost
import SU5TransferCell
/-! Control an unrestricted transverse probe by repeating its time slab. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable (S A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem rectangle_price (k : ℤ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ f : Probe,
      readout (beta 1 q.a) k (dim (S.len q) (A.len q) (E.len q)) f ≤ exp (H/q.a) := by
  have x := rect_limit S A E (spacing L)
  obtain ⟨B,R,v⟩ := mesh_mass k (rect_pos S A E) x
  have t := ((spacing L).const_mul B).add
    (((MarkFlow.ratio_limit x).const_mul R).mul_const 4)
  let z := B*0+R*MarkFlow.boxRatio (rect_size S A E)*4
  have b : z < |z|+1 := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨|z|+1,by positivity,?_⟩
  filter_upwards [v,t.eventually (gt_mem_nhds b)] with q u w f
  refine (u f).trans (exp_le_exp.mpr ((le_div_iff₀ q.pos).mpr ?_))
  refine le_trans (le_of_eq ?_) w.le
  have g := q.pos
  simp only [rectangle,id_eq,beta,mul_one]
  field_simp

lemma blocks_room (q : Mesh 1) (δ : ℝ) : δ ≤ q.a * ((2*blocks δ q:ℕ):ℝ) := by
  have h : δ/q.a < (blocks δ q:ℝ) := by
    simpa only [blocks,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (δ/q.a)
  rw [mul_comm]
  exact (div_le_iff₀ q.pos).mp (h.le.trans (by exact_mod_cast
    (show blocks δ q ≤ 2*blocks δ q by omega)))

theorem repeated_price (k : ℤ) (r : ℕ) (p : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ f : Probe,
      readout (beta 1 q.a) k (dim (span r (blocks δ q)) (A.len q) (E.len q)) f ≤
        exp (((2*blocks δ q:ℕ):ℝ)*H) := by
  obtain ⟨H,e,y⟩ := rectangle_price (commonArm r L p) A E k
  refine ⟨H/δ,by positivity,?_⟩
  filter_upwards [y] with q u f
  refine (u f).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀' q.pos,← mul_assoc,← mul_div_assoc,le_div_iff₀ p,mul_comm H]
  exact mul_le_mul_of_nonneg_right (blocks_room q δ) e.le

end YMCS.Marked.Shell.LocalPhase
end
