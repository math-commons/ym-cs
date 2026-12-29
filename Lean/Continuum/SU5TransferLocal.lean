import SU5TransferCost
/-! A uniform asymptotic bound for the original complex expectation at fixed integer level.
The supported test may vary with the mesh. Neither positivity nor convergence is assumed. -/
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


/-- A single threshold works for every supported mask, even for a growing width. -/
theorem local_unit (k : ℤ) (h : L ∈ sizes) {r : Mesh 1 → ℕ} (w : narrow L r)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ f : Probe, (∀ t, block (r o) t f) →
      readout (beta 1 o.a) k o.sides f ≤ Real.exp ε := by
  obtain ⟨δ,p,d⟩ := room h
  have q := half_pos e
  filter_upwards [moving_fit h w p d,moving_mass k w p q,
    (moving_expense k h w p).eventually (gt_mem_nhds q)] with o b u v f z
  have g := copies_pos δ r o
  have a := signed_chess (beta_pos o).le k g z (b 2) (b 0) (b 1)
  rw [identity_dim] at a
  conv_rhs => rw [← add_halves ε]
  refine remove_power g ?_ (u (fill (r o) (copies δ r o) f))
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (readout_nn _ _ _ _))
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp v).le

theorem fixed_unit (k : ℤ) (h : L ∈ sizes) (r : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ f : Probe, (∀ t, block r t f) →
      readout (beta 1 o.a) k o.sides f ≤ Real.exp ε := by
  apply local_unit k h (r := fun _ => r) _ e
  unfold narrow
  simpa using ((spacing L).pow 2).mul_const (((r:ℝ)+1)^3)

end YMCS.Marked.Shell.Unpaired
end
