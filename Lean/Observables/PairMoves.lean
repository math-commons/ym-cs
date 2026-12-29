import PairBudget

/-!
# One time and two transverse moves on the same signed lattice
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

lemma Budget.side (u : Budget l n J ε) (g : Room P n) (p : 0 ≤ H)
    (x : Full l P a b (2*n) H) (f : Front T) (e : T.card = 2)
    (i : 2*n ≤ a) (j : a ≤ 4*n) (k : 2*n ≤ b) (y : b ≤ 4*n) :
    ∀ᶠ w in BoxControl.fine,
      |‖observation l P a b (2*n) T w‖ - ‖observation l P a b (4*n) T w‖| ≤
        H^2*ε := by
  have z := x.read (g.mono (by omega)) (g.mono (by omega)) (g.mono (by omega)) p
    (Board.join T T)
  rw [twice_card f,e] at z
  filter_upwards [z,u.price a b i j k y,(g.mono (by omega : n ≤ 2*n)).safe,
    (g.mono (by omega : n ≤ 4*n)).safe] with w t v m r
  have h := u.nn
  rw [abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul]
  exact (cross_change f (by have := u.pos;omega : 0 < 2*n)
    (by omega : 2*n ≤ 4*n) m r l a b).trans
      (mul_le_mul t v (abs_nonneg _) (by positivity))

lemma Budget.time (u : Budget l n J ε) (g : Room P n) (p : 0 ≤ H)
    (x : Full l P (2*n) (2*n) n H) :
    ∀ᶠ w in BoxControl.fine,
      |value l P (2*n) (2*n) (2*n) w - value l P (2*n) (2*n) (4*n) w| ≤
        J*ε*H^2 := by
  have z := x.read (g.mono (by omega)) (g.mono (by omega)) g p mirror
  rw [mirror_size] at z
  have v := u.fee (2*n) (2*n) n (by omega) (by omega) (by omega)
    (by omega) le_rfl (by omega)
  filter_upwards [z,v,u.price (2*n) (2*n) le_rfl (by omega) le_rfl (by omega),g.safe,
    (g.mono (by omega : n ≤ 2*n)).safe,(g.mono (by omega : n ≤ 4*n)).safe]
    with w y b a k m t
  have e := time_step (H:=H) u.one (sq_nonneg ε) u.pos k m t b a y
  rwa [Real.sqrt_sq u.nn] at e

#print axioms Budget.side
#print axioms Budget.time

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
