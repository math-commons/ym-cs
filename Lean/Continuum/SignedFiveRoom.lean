import SignedFiveBend
/-! Choose a macroscopic reference time for the finite scalar differences. -/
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


variable {D : Mesh 1 → ℕ} {δ : ℝ}

def extraArm (h : L ∈ sizes) (v : Tiny (approach thermalNode L) id D) :
    Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun o => (o.sides 2).val + D o,fun o => (o.counts 2).trans (Nat.le_add_right _ _),
    L 2,h 2,by
    have t := (physicalArm h 2).reaches.add v
    rw [add_zero] at t
    refine t.congr fun o => ?_
    simp only [id_eq,physicalArm,Nat.cast_add,mul_add]⟩

def budget (k : ℤ) (δ : ℝ) (o : Mesh 1) (d : ℕ) :=
  o.a * ((2*blocks δ o:ℕ):ℝ) *
    price (beta 1 o.a) k (o.sides 0).val (o.sides 1).val (2*blocks δ o) ((o.sides 2).val+d)

lemma budget_pos (k : ℤ) (δ : ℝ) (o : Mesh 1) (d : ℕ) : 0 < budget k δ o d :=
  mul_pos (mul_pos o.pos (by have := blocks_pos δ o; positivity)) (Real.exp_pos _)

lemma budget_floor (k : ℤ) (h : L ∈ sizes) (p : 0 < δ)
    (v : Tiny (approach thermalNode L) id D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, c ≤ budget k δ o (D o) := by
  obtain ⟨z,q⟩ := arm_limit (commonArm 0 L p) (extraArm h v)
    (physicalArm h 0) (physicalArm h 1) (spacing L) k
  have u := ((block_length (r:=id) (spacing L) p).const_mul 2).mul
    (Real.continuous_exp.continuousAt.tendsto.comp q)
  have t : 0 < 2*δ*Real.exp z := by positivity
  refine ⟨_,half_pos t,?_⟩
  filter_upwards [u.eventually (lt_mem_nhds (half_lt_self t))] with o a
  refine a.le.trans_eq ?_
  simp only [commonArm,extraArm,physicalArm,span,Function.comp_apply,id_eq,budget,price,
    Nat.zero_add,mul_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma reserve_time (h : L ∈ sizes) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      1+6*blocks δ o ≤ (o.sides 2).val := by
  let t := L 2/12
  have u := h 2
  have p : 0 < t := by unfold t; positivity
  have b : 6*t < L 2 := by unfold t; linarith
  refine ⟨t,p,?_⟩
  have x := (physicalArm h 2).reaches.sub
    ((spacing L).add ((block_length (r:=id) (spacing L) p).const_mul 6))
  rw [zero_add] at x
  filter_upwards [x.eventually (lt_mem_nhds (sub_pos.mpr b))] with o f
  have v := (sub_pos.mp f).le
  change o.a + 6*(o.a*(blocks t o:ℝ)) ≤ o.a * (o.sides 2).val at v
  rw [mul_left_comm 6] at v
  have j : (1:ℝ) + 6*(blocks t o:ℝ) ≤ (o.sides 2).val :=
    le_of_mul_le_mul_left (by simpa only [mul_add,mul_one] using v) o.pos
  exact_mod_cast j

end YMCS.Marked.Shell.LocalPhase
end
