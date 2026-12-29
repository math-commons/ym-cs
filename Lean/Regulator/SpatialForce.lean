import ForceDecay
import PeriodDistance

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

open YMCS.Ward.Path Real

lemma max_side (x y : Site M) :
    ∃ k : Axis, dist (locate y) (locate x) ≤ 3 * |(((y-x) k).valMinAbs:ℝ)| := by
  let f := fun k => ((offset x y k).natAbs : ℝ)
  obtain ⟨k,_,w⟩ := exists_max_image univ f univ_nonempty
  refine ⟨k,?_⟩
  change |(1:ℝ)| * length y x ≤ _
  have e : f k = |(((y-x) k).valMinAbs:ℝ)| := by
    simp [f,offset,← Int.cast_abs]
  rw [abs_one,one_mul,← e]
  have a := sum_le_sum (s := univ) (fun j hj => w j hj)
  simp only [sum_const,card_univ,nsmul_eq_mul] at a
  simpa [Axis,f,Ward.Path.length] using a

/-- A bound on every Fourier matrix entry in the ordinary torus
distance. The kernel is normalized per unit incoming Wilson coefficient. -/
theorem spatial_kernel (ht : 0 < τ) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x y : Site M) (i j : Axis),
      ‖kernel C (y-x) i j‖ ≤ D * exp (-γ * dist (locate y) (locate x)) := by
  obtain ⟨s,B,h,b,t⟩ := kernel_axis ht
  have a : 0 < log 2 := log_pos (by norm_num)
  refine ⟨s/(2*π)*log 2/3,2*B,by positivity,by positivity,?_⟩
  intro N y C o u v i j
  obtain ⟨k,g⟩ := max_side u v
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (t o (v-u) i j k)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply exp_le_exp.mpr
  have e := mul_le_mul_of_nonneg_left g (show 0 ≤ s/(2*π)*log 2/3 by positivity)
  exact e.trans_eq (by ring)
end
end YMCS.Torus.Schur.Window
