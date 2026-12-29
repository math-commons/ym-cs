import SignedFiveSlabBill
import SignedFiveSlabSize
import CloverShellChargeExpense
/-! The number of marked slabs may grow linearly in the length, with a fixed positive free fraction. -/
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

theorem moving_slabs (k : ℤ) (r : ℕ) (p : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      Slabs (beta 1 q.a) k (S.len q) (A.len q) (E.len q) r (blocks δ q) H := by
  obtain ⟨C,c,v⟩ := rate_on_arms S A E k r p
  obtain ⟨H,h,u⟩ := repeated_price A E k r p
  refine ⟨H+C,by positivity,?_⟩
  filter_upwards [v,u] with q g y
  exact g.slabs (blocks_pos δ q) c.le y

lemma free_space (h : L ∈ sizes) {η : ℝ} (e : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ G : ℕ, η * (q.sides 2).val ≤ G → 1+6*blocks δ q ≤ G := by
  let t := η*L 2 / 12
  have b := h 2
  have p : 0 < t := by unfold t; positivity
  have a : 6*t < η*L 2 := by unfold t; linarith [mul_pos e b]
  have x := ((physicalArm h 2).reaches.const_mul η).sub
    ((spacing L).add ((block_length (r:=id) (spacing L) p).const_mul 6))
  rw [zero_add] at x
  refine ⟨t,p,?_⟩
  filter_upwards [x.eventually (lt_mem_nhds (sub_pos.mpr a))] with q w G y
  have v := (sub_pos.mp w).le
  change q.a + 6*(q.a*(blocks t q:ℝ)) ≤ η*(q.a*(q.sides 2).val) at v
  rw [mul_left_comm 6,mul_left_comm η] at v
  have j : (1:ℝ) + 6*(blocks t q:ℝ) ≤ η*(q.sides 2).val :=
    le_of_mul_le_mul_left (by simpa only [mul_add,mul_one] using v) q.pos
  exact_mod_cast j.trans y

theorem slab_limit (k : ℤ) (r : ℕ) (h : L ∈ sizes) {η : ℝ} (e : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (x : Stack r) (d : ℕ),
      0 < d → (q.sides 2).val = x.steps+1+d → η * (q.sides 2).val ≤ ((x.gaps+d:ℕ):ℝ) →
        readout (beta 1 q.a) k q.sides x.probeAt ≤ exp (x.count*H) := by
  obtain ⟨δ,p,u⟩ := free_space h e
  obtain ⟨H,w,y⟩ := moving_slabs (physicalArm h 2) (physicalArm h 0) (physicalArm h 1) k r p
  refine ⟨H,w,?_⟩
  filter_upwards [u,y] with q z v x d a t b
  have g := v x d a t (z _ b)
  simp only [physicalArm,identity_dim] at g
  exact g

end YMCS.Marked.Shell.LocalPhase
end
