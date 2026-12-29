import SignedFiveSuppression
/-! The Wilson action on a growing patch has an exponential signed tail. -/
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


def ActionTail (k : ℤ) (β B : ℝ) (N : Shape) (r : ℕ) :=
  ∀ (m : ℕ), m ≤ r → ∀ (F : Field N → ℂ), Box r F → ∀ v : ℝ, Rare m v F →
    ‖expectation β k F‖ ≤ Real.exp (B*((r:ℝ)+1)^3 - β*v/16)

theorem local_tail (k : ℤ) (h : L ∈ sizes) {w : Mesh 1 → ℕ} (a : narrow L w) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ActionTail k (beta 1 o.a) B o.sides (w o) := by
  obtain ⟨δ,p,d⟩ := room h
  obtain ⟨C,c,t⟩ := cube_tilts 0
  have := tariff_nn k
  refine ⟨512*tariff k+8*C+6,by positivity,?_⟩
  let R := fun o => radius (w o)
  have z : narrow L R := wide_narrow a
  filter_upwards [moving_fit h z p d,log_copy z p,(large_beta (r:=id) (spacing L)).eventually t,
    (moving_expense k h z p).eventually (gt_mem_nhds zero_lt_one),all_fit h z]
    with o b u s e l m j F g v y
  let i := copies δ R o
  have f : 0 < i := copies_pos δ R o
  have r : w o + 1 ≤ radius (w o) := by unfold radius Unpaired.width; omega
  have x (d : Axis) : m+1 ≤ (o.sides d).val := (le_trans (by omega) r).trans (l d)
  refine (sample_rare (w o) i (beta_pos o) k f (s _ (by positivity)).1 u x (by omega) ?_
    (g.grow (by omega)) y).trans (full_cost k _ _ _)
  intro F t
  have q := signed_chess (beta_pos o).le k f t (b 2) (b 0) (b 1)
  rw [identity_dim] at q
  refine q.trans (mul_le_mul_of_nonneg_left ?_ (readout_nn _ _ _ _))
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp e).le

end YMCS.Marked.Shell.LocalPhase
end
