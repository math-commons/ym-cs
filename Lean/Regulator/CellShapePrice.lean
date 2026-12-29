import CellSort
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

open Vacuum.Forest
variable {N D H : Shape}

lemma full_shape (v : Full (r+1) D) :
    D = dim (2*(r+1)) (2*(r+1)) (2*(r+1)) := by
  funext i
  apply PNat.eq
  rw [v]
  fin_cases i <;> exact (max_eq_right (by omega : 1 ≤ 2*(r+1))).symm

lemma half_price (v : Half (r+1) H) :
    partition β K j H = cost β K j (r+1) (2*(r+1)) (2*(r+1)) .empty := by
  have e : H = dim (2*(r+1)) (r+1) (2*(r+1)) := by
    funext i
    apply PNat.eq
    rw [v]
    fin_cases i
    · exact (max_eq_right (by omega : 1 ≤ r+1)).symm
    · exact (max_eq_right (by omega : 1 ≤ 2*(r+1))).symm
    · exact (max_eq_right (by omega : 1 ≤ 2*(r+1))).symm
  rw [e]
  exact empty_swap _ _ _

lemma cube_price (v : Full (r+1) D) (p : Perm) (f : Probe) :
    price β K j D f = cost β K j (2*(r+1)) (2*(r+1)) (2*(r+1)) (relabel p f) := by
  have a : D = D ∘ p := by
    funext i
    exact PNat.eq ((v i).trans (v (p i)).symm)
  calc
    _ = price β K j (D ∘ p) f := by rw [← a]
    _ = price β K j D (relabel p f) := Rigid.change_axes _ _
    _ = _ := by rw [full_shape v]

lemma sorted_prices (p : Perm) (w : N = dim s a b ∘ p) (f : Probe) :
    partition β K j N = cost β K j s a b .empty ∧
      price β K j N f = cost β K j s a b (relabel p f) := by
  rw [w]
  exact ⟨Rigid.change_axes p .empty,Rigid.change_axes p f⟩

end Chart

end Bridge

end
end YMCS.Torus
