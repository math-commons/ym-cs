import CloverShellChargeExpense
/-! The actual signed one-cell estimate on every sufficiently fine mesh. The loss can be made arbitrarily small independently of the local probe. -/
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

def CopiesBound (k : ℤ) (r : ℕ) (δ ε : ℝ) (o : Mesh 1) :=
  ∀ f : Probe, (∀ t, block r t f) →
    let i := blocks δ o
    readout (beta 1 o.a) k o.sides f ^ ((2*i)^3) ≤
      readout (beta 1 o.a) k (board r i) (fill r i f) * Real.exp ε ^ ((2*i)^3)

theorem moving_chess (k : ℤ) (h : L ∈ sizes) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ o : Mesh 1 in approach thermalNode L, CopiesBound k r δ ε o := by
  obtain ⟨δ,p,v⟩ := fits_arm h r
  refine ⟨δ,p,fun ε q => ?_⟩
  filter_upwards [v,(expense_vanishes k h p r).eventually (gt_mem_nhds q)] with o b e f z
  let i := blocks δ o
  have g := blocks_pos δ o
  have a := signed_chess (beta_pos o).le k g z (b 2) (b 0) (b 1)
  rw [identity_dim] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (readout_nn _ _ _ _))
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp e).le

lemma remove_power {x y t ε : ℝ} (h : 0 < i)
    (a : x ^ ((2*i)^3) ≤ y * Real.exp ε ^ ((2*i)^3))
    (b : y ≤ Real.exp (((2*i:ℕ):ℝ)^3 * t)) : x ≤ Real.exp (t+ε) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2*i)^3 ≠ 0) (Real.exp_pos _).le
  rw [Real.exp_add,mul_pow (Real.exp t)]
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.exp_nat_mul,Nat.cast_pow]
  exact b

end Unpaired

end YMCS.Marked.Shell
end
