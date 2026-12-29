import SignedFiveDouble
/-! The complex observable bound sharpens to one on tori with even time extent.
The number of reflection steps is chosen before the mesh threshold. -/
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


variable {w : Mesh 1 → ℕ}
lemma double_narrow (a : narrow L w) : narrow L (fun o => 2*w o+1) := by
  unfold narrow at *
  have b := a.const_mul 8
  rw [mul_zero] at b
  refine b.congr fun o => ?_
  push_cast
  ring

lemma fits_half (h : L ∈ sizes) (a : narrow L w) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, 2*(w o+1) < (o.sides 2).val := by
  have b := (physicalArm h 2).reaches.sub (a.length.const_mul 2)
  rw [mul_zero,sub_zero] at b
  filter_upwards [b.eventually (lt_mem_nhds (h 2))] with o t
  have q := sub_pos.mp t
  change 2*(o.a*((w o:ℝ)+1)) < o.a * (o.sides 2).val at q
  rw [mul_left_comm] at q
  exact_mod_cast lt_of_mul_lt_mul_left q o.pos.le

theorem power_bound (k : ℤ) (h : L ∈ sizes) (a : narrow L w) (j : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ∀ F : Field o.sides → ℂ, Box (w o) F →
        ‖expectation (beta 1 o.a) k F‖ ^ (2^j) ≤ 4 * Real.exp 1 := by
  induction j generalizing w with
  | zero =>
    filter_upwards [crude k h a] with o u _ F g
    simpa using u F g
  | succ j ih =>
    filter_upwards [ih (double_narrow a),fits_half h a] with o b g y F f
    obtain ⟨t,e⟩ := y
    have q : (o.sides 2).val = (t-1)+1+(t-1)+1 := by omega
    have u := f.square (beta_pos o).le k q (by omega)
    rw [pow_succ',pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) u _).trans
      (b ⟨t,e⟩ _ f.double)

/-- Signed estimates hold for all bounded complex insertions on the patch, including a
measurable phase chosen separately at every cutoff. -/
theorem complex_unit (k : ℤ) (h : L ∈ sizes) (a : narrow L w) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ∀ F : Field o.sides → ℂ, Box (w o) F →
        ‖expectation (beta 1 o.a) k F‖ ≤ 1 + ε := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ)<1+ε by linarith)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  obtain ⟨j,g⟩ := (t.eventually (eventually_ge_atTop (4 * Real.exp 1))).exists
  filter_upwards [power_bound k h a j] with o b y F f
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^j ≠ 0) (by positivity)
    ((b y F f).trans g)

end YMCS.Marked.Shell.LocalPhase
end
