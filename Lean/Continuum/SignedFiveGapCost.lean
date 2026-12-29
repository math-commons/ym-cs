import SignedFiveGapFraction
import CloverShellLayoutReach
/-! Uniform correction per mark before the root. The number of slabs does not enter the constants. -/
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

def perSlab (C D : ℝ) (r : ℕ) := D + slope C * ((r:ℝ)+1)

theorem price_per_slab (p : 0 ≤ β) (z : 0 < i) (x : Stack r) (e : s = x.steps+1+d)
    (b₀ : 1+6*i ≤ x.gaps+d) (t : |penalty β k (2*i) s a b| ≤ C)
    {D : ℝ} (f : |penalty β k s (span r i) a b| ≤ D) :
    pooled β k a b s i d x ≤ x.count * perSlab C D r := by
  have b₁ : s = x.gaps + d + x.count * (r+1) := by rw [e,x.length_total]; omega
  have w := gap_fraction p z b₁ b₀ t
  rw [pooled]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans f)
    (Nat.cast_nonneg x.count)) (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (2*i)))).trans_eq ?_
  rw [mul_left_comm ((2*i:ℕ):ℝ),mul_div_cancel₀ _ (by positivity : ((2*i:ℕ):ℝ) ≠ 0)]
  unfold perSlab
  push_cast
  ring

def PooledRate (β : ℝ) (k : ℤ) (s a b r i : ℕ) (C : ℝ) :=
  ∀ (x : Stack r) (d : ℕ), 0 < d → s = x.steps+1+d → 1+6*i ≤ x.gaps+d →
    readout β k (dim s a b) x.probeAt ^ (2*i) ≤
      x.bill (fun f => readout β k (dim (span r i) a b) (expand r 2 i f)) *
        exp (x.count * C)

variable (S A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem rate_on_arms (k : ℤ) (r : ℕ) (p : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      PooledRate (beta 1 q.a) k (S.len q) (A.len q) (E.len q) r (blocks δ q) C := by
  obtain ⟨C,c,y⟩ := bound_arm (commonArm 0 L p) S A E k
  obtain ⟨D,w,z⟩ := bound_arm S (commonArm r L p) A E k
  have t := slope_pos c.le
  refine ⟨perSlab C D r,by unfold perSlab; positivity,?_⟩
  filter_upwards [y,z] with q u g x d h e b
  have i := blocks_pos δ q
  have v := (beta_pos q).le
  simp only [commonArm,span,Nat.zero_add,mul_one] at u
  exact (pooled_split v k _ _ i x h e).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (price_per_slab v i x e b u g))
      (x.nonneg fun _ => norm_nonneg _))

end YMCS.Marked.Shell.LocalPhase
end
