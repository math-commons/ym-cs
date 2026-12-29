import TorusMarkMesh
/-! Control the number of plaquettes by the fourth power of the coupling on every moving box. -/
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

lemma card_scaled (r : Mesh 1) :
    (Fintype.card (Site r.sides × Axis):ℝ) * r.a^3 = 3 * ∏ i, lengths r i := by
  have f (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
  rw [Fintype.card_prod,f,Nat.cast_mul,Nat.cast_prod]
  simp only [lengths,prod_mul_distrib,prod_const,card_univ,Axis,Fintype.card_fin]
  push_cast
  ring

theorem eventual_card (a : Tendsto (fun i => (r i).a) F (𝓝 0))
    (t : Tendsto (fun i => lengths (r i)) F (𝓝 L)) :
    ∀ᶠ i in F, (Fintype.card (Site (r i).sides × Axis):ℝ) ≤ (beta 1 (r i).a)^4 := by
  have v := tendsto_finsetProd (f := fun j i => lengths (r i) j) univ
    (fun j _ => (tendsto_pi_nhds.mp t) j)
  have u := (v.const_mul 3).mul a
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4^4))] with i h
  change 3 * (∏ j, lengths (r i) j) * (r i).a < 4^4 at h
  rw [← card_scaled, mul_assoc,← pow_succ] at h
  rw [beta,mul_one,div_pow,le_div_iff₀ (pow_pos (r i).pos _)]
  exact h.le

end YMCS.Marked.Stencil
end
