import SignedFiveLift
import SignedFiveBulk
/-! The subdivision of the original patch is independent of the time length of its host. -/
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


lemma piece_bound (k : ℤ) (q : Mesh 1) (d : ℕ) (e : (q.sides 2).val = 2*(m+1))
    (a : r ≤ m) (b : ∀ j, r ≤ (q.sides j).val)
    (u : ∀ G : Field q.sides → ℂ, Box (2*r+1) G → ‖expectation (beta 1 q.a) k G‖ ≤ 2)
    (h : Box r F) (j : Fin 4) :
    ‖value (beta 1 q.a) k (stretch q d).sides (mask h j) -
      value (beta 1 q.a) k q.sides (mask h j)‖ ≤ Real.sqrt (2*bend k q d) := by
  have v := length_difference (beta_pos q).le k (q.sides 0).val (q.sides 1).val d
    (wider a (mask_local h j 2))
  dsimp only at v
  rw [← e,stretch_dim,identity_dim,seam_charge h j b a e] at v
  exact Real.le_sqrt_of_sq_le (v.trans (mul_le_mul_of_nonneg_right
    (u _ ((h.pull b).part j).double) (abs_nonneg _)))

lemma finite_compare (k : ℤ) (q : Mesh 1) (d : ℕ) (y : Even (q.sides 2).val)
    (g : 2*(r+1) < (q.sides 2).val) (b : ∀ j, r ≤ (q.sides j).val)
    (u : ∀ G : Field q.sides → ℂ, Box (2*r+1) G → ‖expectation (beta 1 q.a) k G‖ ≤ 2)
    (h : Box r F) :
    ‖expectation (beta 1 q.a) k (pullBox F (M := (stretch q d).sides)) -
      expectation (beta 1 q.a) k (pullBox F (M := q.sides))‖ ≤
      4 * Real.sqrt (2*bend k q d) := by
  obtain ⟨m,e⟩ := y
  have t : (q.sides 2).val = 2*(m-1+1) := by omega
  rw [read_parts h,read_parts h,← sum_sub_distrib,← weight_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (piece_bound k q d t (by omega) b u h j) (norm_nonneg _)

variable {w D : Mesh 1 → ℕ}

lemma all_fit (h : L ∈ sizes) (a : narrow L w) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ j, w o ≤ (o.sides j).val := by
  refine eventually_all.mpr fun j => ?_
  have b := (physicalArm h j).reaches.sub a.length
  rw [sub_zero] at b
  filter_upwards [b.eventually (lt_mem_nhds (h j))] with o t
  have q := sub_pos.mp t
  change o.a*((w o:ℝ)+1) < o.a * (o.sides j).val at q
  have v : (w o:ℝ) ≤ (o.sides j).val :=
    (le_add_of_nonneg_right zero_le_one).trans (lt_of_mul_lt_mul_left q o.pos.le).le
  exact_mod_cast v

theorem local_compare (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Even (o.sides 2).val →
      ∀ (N : Shape) (F : Field N → ℂ), Box (w o) F →
       ‖expectation (beta 1 o.a) k (pullBox F (M := (stretch o (D o)).sides)) -
         expectation (beta 1 o.a) k (pullBox F (M := o.sides))‖ ≤ ε := by
  have p := (((bend_limit k h v).const_mul 2).sqrt).const_mul 4
  rw [mul_zero,Real.sqrt_zero,mul_zero] at p
  filter_upwards [fits_half h a,all_fit h a,complex_unit k h (double_narrow a) zero_lt_one,
    p.eventually (gt_mem_nhds e)] with o g b t j y N F f
  exact (finite_compare k o (D o) y g b
    (fun G q => (t y G q).trans_eq (by norm_num)) f).trans j.le

end YMCS.Marked.Shell.LocalPhase
end
