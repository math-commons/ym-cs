import PairPrice

/-!
# Any number of box doublings from one eight-copy estimate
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

lemma Chain.cascade (u : Chain l J E n) (g : Room P n) (p : 0 ≤ H)
    (x : Full l P n n n H) (k : ℕ) :
    ∀ᶠ w in BoxControl.fine,
      |cubePair l P (2*n) w - cubePair l P (2*(2^k*n)) w| ≤ 2*cost J*E n*H^2 := by
  induction k generalizing n H with
  | zero =>
    obtain ⟨b,_⟩ := u.stages n le_rfl
    have i := cost_nn b.one
    have j := b.nn
    simp only [pow_zero,one_mul,sub_self,abs_zero]
    exact .of_forall fun _ => by positivity
  | succ k ih =>
    obtain ⟨b,y⟩ := u.stages n le_rfl
    have j := zero_le_one.trans b.one
    have r := ih u.next (g.mono (by omega)) (by positivity) (b.double x g)
    have f := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left y (cost_nn b.one)) (sq_nonneg H)
    rw [pow_succ,mul_assoc]
    filter_upwards [b.triple g p x,r] with w a c
    rw [show 4*n=2*(2*n) by omega] at a
    exact (abs_sub_le _ (cubePair l P (2*(2*n)) w) _).trans
      ((add_le_add a c).trans (by linarith only [f]))

def pairView (l : ℕ) (P : Plan m) (n : ℕ) :=
  ‖InfiniteBox.sign P * view l (pair P P) n n n‖

lemma pair_limit (l : ℕ) (h : Valid P) (q : 0 < n)
    (v : Clear (pair P P) (periods n n n)) :
    Tendsto (cubePair l P n) BoxControl.fine (𝓝 (pairView l P n)) := by
  have t := (placed_limit l v (G:=grid q) (rect_limit _ _ _ BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (tracks_pair (track h) (track h))).const_mul (InfiniteBox.sign P)
  exact t.norm.congr fun w => read_norm q l w P

#print axioms Chain.cascade
#print axioms pair_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
