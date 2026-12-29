import CloverShellSlab
/-! The only additional cost for a non-aligned torus is a logarithmic difference of same-coupling partition functions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}
variable {C D : ℝ}

def surplus (Z : Shape → ℝ) (i : ℕ) :=
  2 * Real.log (Z (slab i)) - Real.log (Z (board 1 i))

lemma eight_price {x y P : ℝ} (q : P ≤ T) (g : x^8 ≤ Real.exp (11*P)*y)
    (b : y ≤ Real.exp (C-β*s/16)) :
    x ≤ Real.exp ((11*T+C)/8 - β*s/128) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ) ≠ 0) (Real.exp_pos _).le
  refine (g.trans (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith

def levels (β : ℝ) (k : ℤ) (i : ℕ) :=
  max (surplus (fun M => mass M (Torus.gauge β)) i)
    (surplus (fun M => mass M (paired β k)) i)

theorem compare_tails (h : 0 < i) (w : Tall (4*i) N) (p : 0 ≤ β)
    (b : CubeTails k β C i) (u : levels β k i ≤ T) (x : Site N) (s : ℝ) (d : Axis) :
    probability (Torus.gauge β) (x,d) s ≤ Real.exp ((11*T+C)/8 - β*s/128) ∧
    probability (paired β k) (x,d) s ≤ Real.exp ((11*T+C)/8 - β*s/128) := by
  have a : Tall (2*(2*i-1+1)) N := fun j => by have := w j; omega
  obtain ⟨l,m⟩ := reflected_single_cell p k a (slab_full h) (slab_half h) x 0
    (larger_flag h s d)
  obtain ⟨j,q⟩ := max_le_iff.mp u
  have e := b d s
  rw [← hit_flag,← hit_flag]
  refine ⟨eight_price j l ?_,eight_price q m ?_⟩
  · exact (hit_le (0 : Site (board 1 i)) (gauge_integrable β)
      (fun U => (gauge_pos β U).le) _ _).trans ((hit_flag _ _ _ _).le.trans e.1)
  exact (hit_le (0 : Site (board 1 i)) (paired_integrable β k)
    (paired_nonneg β k) _ _).trans ((hit_flag _ _ _ _).le.trans e.2)

end YMCS.Marked.Shell
end
