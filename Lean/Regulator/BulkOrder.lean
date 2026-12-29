import BulkHeat
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

def unitHalf : Shape := fun i => if i = 0 then 1 else 2
lemma unit_full : Full 1 (cube 2) := fun _ => rfl
lemma unit_half : Half 1 unitHalf := by
  intro i
  unfold unitHalf
  split <;> rfl

lemma HeatLimit.order (h : HeatLimit z) (p : Tall 2 M) (s : M ≤ N) :
    perSite z N ≤ perSite z M := by
  simpa only [per_site,Nat.cast_one,one_pow,one_mul,sub_nonneg] using
    (h.span zero_lt_one unit_full unit_half p s).1

lemma HeatLimit.bdd (h : HeatLimit z) :
    BddBelow (perSite z '' {M | Tall 2 M}) := by
  refine ⟨(log (z (cube 2))-7*(2*log (z unitHalf)-log (z (cube 2))))/count (cube 2),?_⟩
  rintro _ ⟨N,v,rfl⟩
  have x := (heat_sandwich h unit_full unit_half v).1
  rw [perSite,le_div_iff₀ (count_pos N)]
  exact le_trans (le_of_eq (by ring)) x

lemma HeatLimit.floor (h : HeatLimit z) (p : Tall 2 M) : bulkPrice z ≤ perSite z M :=
  csInf_le h.bdd ⟨M,p,rfl⟩

end
end YMCS.Torus.Bridge.Chart
