import SignedFiveFaces
/-! A diverging number of disjoint copies still pays the logarithmic comparison cost. -/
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


variable {w : Mesh 1 → ℕ} {δ : ℝ}

lemma fit_fixed (L : Period) (r : ℕ) : narrow L (fun _ => r) := by
  unfold narrow
  simpa using ((spacing L).pow 2).mul_const (((r:ℝ)+1)^3)

lemma wide_narrow (a : narrow L w) : narrow L (fun o => radius (w o)) := by
  unfold narrow at *
  have j := a.const_mul (8^3)
  rw [mul_zero] at j
  refine j.congr fun o => ?_
  have u := congrArg (Nat.cast : ℕ → ℝ) (exact_width (w o))
  unfold Unpaired.width at u
  push_cast at u
  rw [u]
  ring

lemma beta_copy (a : narrow L w) (p : 0 < δ) :
    Tendsto (fun o => beta 1 o.a / (copies δ w o:ℝ)^3)
      (approach thermalNode L) (𝓝 0) := by
  have z := ((show Tendsto _ _ _ from a).const_mul 4).div
    ((copies_length a p).pow 3) (by positivity)
  rw [mul_zero,zero_div] at z
  refine z.congr fun o => ?_
  have h := copies_pos δ w o
  have b := o.pos
  rw [Pi.div_apply,beta,mul_one]
  field_simp

lemma log_copy (a : narrow L w) (p : 0 < δ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Real.log (beta 1 o.a) ≤ (copies δ w o:ℝ)^3 := by
  filter_upwards [(beta_copy a p).eventually (gt_mem_nhds zero_lt_one)] with o g
  have b := copies_pos δ w o
  exact (Real.log_le_self (beta_pos o).le).trans ((div_lt_one (by positivity)).mp g).le

end YMCS.Marked.Shell.LocalPhase
end
