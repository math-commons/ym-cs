import BulkArea
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

variable {ι : Type*} {L : Filter ι} {U : ι → Shape}

lemma reciprocal_vanishes (b : ∀ j, Tendsto (fun i => (U i j).val) L atTop) :
    Tendsto (fun i => reciprocal (U i)) L (𝓝 0) := by
  have u (j) : Tendsto (fun i => 1/((U i j).val:ℝ)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (b j))
  simpa only [reciprocal,zero_add] using ((u 2).add (u 0)).add (u 1)

theorem HeatLimit.infinite (h : HeatLimit z)
    (b : ∀ j, Tendsto (fun i => (U i j).val) L atTop) :
    Tendsto (fun i => perSite z (U i)) L (𝓝 (bulkPrice z)) := by
  have e : ∀ᶠ i in L, Tall 2 (U i) :=
    eventually_all.mpr fun j => (b j).eventually (eventually_ge_atTop 2)
  let s := 2*(2*log (z unitHalf)-log (z (cube 2)))
  have u : Tendsto (fun i => s*reciprocal (U i)+bulkPrice z) L (𝓝 (bulkPrice z)) := by
    simpa using ((reciprocal_vanishes b).const_mul s).add_const (bulkPrice z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact e.mono fun i t => h.floor t
  filter_upwards [e] with i t
  have x := (h.surface zero_lt_one unit_full unit_half t).2
  rw [Nat.cast_one,one_pow,one_mul,rep,area,mul_left_comm] at x
  rw [← sub_le_iff_le_add]
  exact (mul_le_mul_iff_right₀ (count_pos _)).mp x

end
end YMCS.Torus.Bridge.Chart
