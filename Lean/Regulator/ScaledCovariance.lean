import CentralRoot

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)
variable {a : Mode x.grid}

lemma central_coef (i : Axis) (z : ℂ) :
    (x.n.val:ℂ)^2 * coef x.n x.q x.dir i central z = x.lead z * x.ratio z i := by
  have e (v : Modes) :
      IntervalSymbol.symbol x.n.val (fun j => -v j) i =
      digit x.n.val (-v i) * (∏ j, digit x.n.val (v j) * digit x.n.val (-v j))^2 / x.n.val := by
    unfold IntervalSymbol.symbol
    simp only [neg_neg]
    simp_rw [fun j => mul_comm (digit x.n.val (-v j)) (digit x.n.val (v j))]
  have b : (x.n.val:ℂ) ≠ 0 := by exact_mod_cast x.n.pos.ne'
  rw [coef,e]
  unfold lead ratio v IntervalSymbol.symbol
  field_simp

theorem scaled_num (g : Along a x.dir z) (p : x.q+a ≠ 0) (i : Axis) :
    x.num τ z i = x.mass z * formula τ x.n x.d x.a (x.q+a) i := by
  have non := x.mass_ne g p
  rw [mass_eq] at non
  have w := right_ne_zero_of_mul non
  have b : Cells.bare x.n (x.q+a) i =
      coef x.n x.q x.dir i central z * (omega (x.v z))⁻¹ + bareTail x.n x.q x.dir i z := by
    rw [← bare_shift _ _ g,← add_sum_erase _ _ (central_mem x.n x.q)]
    rfl
  rw [formula,b,num,extra,← central_coef]
  simp_rw [fun j => drift_shift (x.a j) x.q g i]
  rw [mass_eq]
  field_simp
  ring

end Datum
end
end YMCS.Torus.Schur.Window
