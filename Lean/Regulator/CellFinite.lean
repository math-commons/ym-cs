import CellShapePrice
import CellApproximation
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

theorem realize_for {g : Probe} (p : 0 ≤ β) (h : Tall (2*(r+1)) N)
    (v : Full (r+1) D) (t : Half (r+1) H)
    (z : ∀ d, block r d f)
    (bound : ∀ u : Perm, terminal β K j r (reflected r (relabel u f)) ≤
      terminal β K j r (relabel u g)) :
    Realization (r+1)
      (partition β K j H) (partition β K j D) (partition β K j N)
      (price β K j N f) (price β K j D g) := by
  obtain ⟨s,a,b,u,gt,w,c,e⟩ := sorted h
  obtain ⟨T⟩ := system p K j r
  have i : ∀ d, block r d (relabel u f) := by
    intro d
    obtain ⟨k,rfl⟩ := u.surjective d
    exact (z k).rename u
  obtain ⟨l,q⟩ := sorted_prices (β := β) (K := K) (j := j) u e f
  rw [l,q,half_price t,cube_price v u g,full_shape v]
  exact T.realize (bound u) i gt w c

theorem realize_boxes (p : 0 ≤ β) (h : Tall (2*(r+1)) N)
    (v : Full (r+1) D) (t : Half (r+1) H)
    (z : ∀ d, block r d f) :
    Realization (r+1)
      (partition β K j H) (partition β K j D) (partition β K j N)
      (price β K j N f) (price β K j D f) :=
  realize_for p h v t z (fun _ => last_test p _ _)

theorem finite_wilson (p : 0 ≤ β) (K : ℤ) (a : ℕ) : FiniteWilson K β a := by
  intro N D H w v s x y m l g d z
  cases a with
  | zero => omega
  | succ r =>
    have b : Tall (2*m+1) N := fun i => le_trans (by omega) (w i)
    exact Filter.Eventually.of_forall fun j => by
      obtain ⟨f,c,q,t⟩ := twin_prices (β := β) (K := K) (j := j) (r := r) b z (by omega)
      rw [q,t]
      exact realize_boxes p w v s c

end Chart

end Bridge

end
end YMCS.Torus
