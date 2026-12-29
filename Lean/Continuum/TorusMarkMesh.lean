import TorusMarkFaces
/-! Growth of all counts on arbitrary moving rectangles, including tied choices of reference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}

lemma eventually_tall (a : Tendsto (fun i => (r i).a) F (𝓝 0))
    (h : L ∈ sizes) (t : Tendsto (fun i => lengths (r i)) F (𝓝 L)) (m : ℕ) :
    ∀ᶠ i in F, Tall m (r i).sides := by
  change ∀ᶠ i in F, ∀ j, m ≤ ((r i).sides j).val
  refine eventually_all.mpr fun j => ?_
  have u : Tendsto (fun i => (r i).a * m) F (𝓝 0) := by simpa using a.mul_const (m:ℝ)
  have d := (tendsto_pi_nhds.mp t j).sub u
  rw [sub_zero] at d
  filter_upwards [d.eventually (lt_mem_nhds (h j))] with i f
  have b : (r i).a * m < (r i).a * ((r i).sides j).val := sub_pos.mp f
  have c : (m:ℝ) < ((r i).sides j).val :=
    lt_of_mul_lt_mul_left b (r i).pos.le
  exact_mod_cast c.le

lemma ref_tall (a : Tendsto (fun i => (r i).a) F (𝓝 0)) (m : ℕ) :
    ∀ᶠ i in F, Tall m (cube (r i).ref) := by
  have u := a.mul_const ((m:ℝ)+1/2)
  rw [zero_mul] at u
  filter_upwards [u.eventually (gt_mem_nhds zero_lt_one)] with i b j
  change (r i).a * ((m:ℝ)+1/2) < 1 at b
  have z : (r i).a * m ≤ (r i).a * (r i).ref.val := by
    linarith only [b,(abs_le.mp (r i).nearest).1]
  change m ≤ (r i).ref.val
  exact_mod_cast (le_of_mul_le_mul_left z (r i).pos)

lemma large_beta (a : Tendsto (fun i => (r i).a) F (𝓝 0)) :
    Tendsto (fun i => beta 1 (r i).a) F atTop := by
  have u : Tendsto (fun i => (r i).a) F (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨a,.of_forall fun i => (r i).pos⟩
  simpa only [Function.comp_def,beta,mul_one,div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp u).const_mul_atTop (by norm_num : (0:ℝ) < 4)

end YMCS.Marked.Stencil
end
