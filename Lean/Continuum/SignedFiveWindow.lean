import SignedFivePayment
/-! Transfer the project’s logarithmic face test to any local fine-grid measurement. -/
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


variable {w : Mesh 1 → ℕ} {l c : ℝ}

def LogVolume (L : Period) (w : Mesh 1 → ℕ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
    ((w o:ℝ)+1)^3 ≤ D * Real.log (beta 1 o.a)

lemma LogVolume.fixed (L : Period) (r : ℕ) : LogVolume L (fun _ => r) := by
  refine ⟨1,zero_lt_one,?_⟩
  have s := Real.tendsto_log_atTop.comp (large_beta (r:=id) (spacing L))
  filter_upwards [s.eventually (eventually_ge_atTop (((r:ℝ)+1)^3))] with o t
  rwa [one_mul]

lemma LogVolume.narrow (q : LogVolume L w) : Unpaired.narrow L w := by
  obtain ⟨D,d,y⟩ := q
  have s := (spacing L).const_mul (4*D)
  rw [mul_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
    (Eventually.of_forall (fun o => by positivity)) ?_
  filter_upwards [y] with o e
  have b := o.pos
  refine (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_self (beta_pos o).le) d.le)) (sq_nonneg o.a)).trans_eq ?_
  rw [beta,mul_one]
  field_simp

theorem local_window (k : ℤ) (h : L ∈ sizes) (q : LogVolume L w) (p : 0 < l) (d : 0 < c)
    (j : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ m : ℕ, m+1 ≤ w o →
      ∀ v : ℝ, c * MarkFlow.radius (beta 1 o.a/l) ≤ v →
        LocalCut o.sides (beta 1 o.a) k (w o) m v (o.a^(j+1)) := by
  have a := q.narrow
  obtain ⟨D,_,y⟩ := q
  obtain ⟨C,t,u⟩ := local_tail k h a
  have s := (spacing L).pow (j+1)
  rw [zero_pow (by omega)] at s
  filter_upwards [y,u,all_complex k h a zero_lt_one,s.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)),(large_beta (r:=id) (spacing L)).eventually
    (absorb_power C D p d t.le (j+1))] with o b x f r z m e v g
  have t := z _ b _ g
  have a₀ := o.pos
  rw [id_eq,show 4/beta 1 o.a = o.a by rw [beta,mul_one]; field_simp] at t
  exact x.keep e (beta_pos o).le (fun F H => (f F H).trans (by norm_num)) t r.le

end YMCS.Marked.Shell.LocalPhase
end
