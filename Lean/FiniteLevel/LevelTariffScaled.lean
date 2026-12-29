import LevelTariffRows
/-!
# Recording the exact fraction in the contour parameter
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
open scoped Ring
variable [Fintype ι] [Fintype α] [BorelSpace E] [LinearOrder ι]

variable {x : ℝ}
def scaled (hr : 0 < r) (p : 0 < x) (q : x ≤ 1) : Data ι (Owners T) E ℂ :=
  { data T hr with
    s := Real.sqrt x
    pos := Real.sqrt_pos.mpr p
    small := Real.sqrt_le_one.mpr q }

def charge (hr : 0 < r) (p : 0 < x) (q : x ≤ 1)
    (small : ∀ i, row T i ≤ x/1048576) : Test (scaled T hr p q) where
  u := 1/1048576
  z := 1/1048576
  C := 1
  v w := cost T w/x
  hu := by norm_num
  hz := by norm_num
  hc := le_rfl
  hv w := div_nonneg (cost_nn T w) p.le
  slot _ := le_rfl
  tag _ := rfl
  bound w := by
    change 4^(T.S w.1).card*T.B w.1 ≤ cost T w/x * ((Real.sqrt x)^2*(1/1048576))
    unfold cost
    rw [Real.sq_sqrt p.le]
    exact le_of_eq (by field_simp)
  unit _ h := by obtain ⟨i,rfl⟩ := h; exact le_max_left _ _
  rel := le_rfl
  size := by norm_num
  max := by norm_num
  rows F e := by
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) (root_scaled T p small F e)
    ext w
    simp only [mem_filter,scaled,data]
  roots F e := by
    refine le_trans (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) (row_scaled T p small F e)
    ext w
    simp only [mem_filter,scaled,data]

#print axioms charge

end Tariff

end YMCS.Level.PureGuard
