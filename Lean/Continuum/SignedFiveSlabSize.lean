import SignedFiveGapCost
/-! Uniform operator estimates for a growing number of individually arbitrary slab probes. -/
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

lemma summed_bill (x : Stack r) {v : Probe → ℝ} {H : ℝ}
    (g : ∀ f, 0 ≤ v f) (t : ∀ f, v f ≤ exp H) : x.bill v ≤ exp (x.count * H) := by
  induction x with
  | mark f b => simpa only [Stack.count,Stack.bill,Nat.cast_one,one_mul] using t f
  | blank d => simp [Stack.count,Stack.bill]
  | glue x y p q =>
    rw [Stack.count,Stack.bill,Nat.cast_add,add_mul,exp_add]
    exact mul_le_mul p q (y.nonneg g) (exp_pos _).le

def Slabs (β : ℝ) (k : ℤ) (s a b r i : ℕ) (H : ℝ) :=
  ∀ (x : Stack r) (d : ℕ), 0 < d → s = x.steps+1+d → 1+6*i ≤ x.gaps+d →
    readout β k (dim s a b) x.probeAt ≤ exp (x.count*H)

theorem PooledRate.slabs (z : 0 < i) (w : 0 ≤ C) (p : PooledRate β k s a b r i C)
    {H : ℝ} (v : ∀ f, readout β k (dim (span r i) a b) f ≤ exp (((2*i:ℕ):ℝ)*H)) :
    Slabs β k s a b r i (H+C) := by
  intro x d u y t
  have n : 1 ≤ ((2*i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*i by omega)
  refine le_of_pow_le_pow_left₀ (show 2*i ≠ 0 by omega) (exp_pos _).le
    ((p x d u y t).trans ?_)
  refine (mul_le_mul_of_nonneg_right (summed_bill x (fun _ => norm_nonneg _)
    (fun f => v (expand r 2 i f))) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  have h := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg x.count) w) n
  linarith only [h]

end YMCS.Marked.Shell.LocalPhase
end
