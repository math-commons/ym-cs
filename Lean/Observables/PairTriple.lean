import PairMoves

/-!
# Comparison of reflected pairs on cubes using an octet on a smaller cube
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

def cost (J : ℝ) := J^5 + J^8 + J^10

lemma cost_nn (p : 1 ≤ J) : 0 ≤ cost J := by
  have := zero_le_one.trans p
  unfold cost
  positivity

def cubePair (l : ℕ) (P : Plan m) (n : ℕ) (w : Mesh 1) := value l P n n n w

lemma three {x y z u : ℝ} (i : |x-y| ≤ J*ε*(J*(J*H))^2)
    (j : |y-z| ≤ (J*(J^3*H))^2*ε) (k : |z-u| ≤ (J*(J*(J^3*H)))^2*ε) :
    |x-u| ≤ cost J*ε*H^2 := by
  rw [show x-u=(x-y)+(y-z)+(z-u) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add i j)) k).trans_eq ?_)
  unfold cost
  ring

theorem Budget.triple (u : Budget l n J ε) (g : Room P n) (p : 0 ≤ H)
    (x : Full l P n n n H) :
    ∀ᶠ w in BoxControl.fine, |cubePair l P (2*n) w - cubePair l P (4*n) w|
      ≤ cost J*ε*H^2 := by
  have t : 0 ≤ J := zero_le_one.trans u.one
  have y := u.time g (by positivity) (u.transverse x g)
  have w := u.rise (u.double x g) (g.mono (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) le_rfl
  rw [show 2*(2*n) = 4*n by omega] at w
  have b := u.side g.spin_room (by positivity) w.cycle first_front first_card
    le_rfl (by omega) (by omega) le_rfl
  have c := u.rise w.cycle (g.spin_room.mono (by omega)) (by omega)
    (by omega) (by omega) le_rfl (by omega) le_rfl
  rw [show 2*(2*n) = 4*n by omega] at c
  have d := u.side g.spin_room.spin_room (by positivity) c.cycle second_front second_card
    (by omega) le_rfl (by omega) le_rfl
  filter_upwards [y,b,d] with w i j k
  simp only [second,first,rotate_obs] at j k
  exact three i j k

#print axioms cost_nn
#print axioms three
#print axioms Budget.triple

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
