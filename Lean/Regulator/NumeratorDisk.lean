import FoldDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)

theorem mass_uniform : Uniform (fun x : Datum => x.mass) :=
  finite_sum (fun y : Datum => y.tile) tile_uniform

theorem lead_uniform : Uniform (fun x : Datum => x.lead) :=
  (finite_prod (fun y : Datum => y.ratio) ratio_uniform).pow 4

theorem num_uniform (i : Axis) : Uniform (fun x : Datum => fun z => x.num τ z i) :=
  (lead_uniform.mul (ratio_uniform i)).add (mass_uniform.mul (extra_uniform τ i))

lemma common_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Datum, ∀ i, ‖x.num τ 0 i‖ ≤ K := by
  choose m h e using fun i => (num_uniform τ i).bounded
  exact ⟨1+∑ j, m j, by have := sum_nonneg (s := univ) (fun j _ => (h j).le); linarith,
    fun y i => (e i y).trans ((single_le_sum (f := m) (fun j _ => (h j).le)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))⟩

end Datum
end
end YMCS.Torus.Schur.Window
