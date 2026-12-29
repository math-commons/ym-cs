import TightNodes

/-!
# The plane reflected norm from one sufficiently large eight-copy reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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


lemma pair_view (l : ℕ) (h : Valid P) (q : Room P n)
    (v : Clear (pair P P) (periods n n n)) (p : 0 ≤ H) (b : Full l P n n n H) :
    ‖InfiniteBox.sign P * view l (pair P P) n n n‖ ≤ H^2 := by
  haveI := BoxControl.fine_live
  have t := (placed_limit l v (G:=grid q.1) (rect_limit _ _ _ BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (tracks_pair (track h) (track h))).const_mul (InfiniteBox.sign P)
  refine le_of_tendsto t.norm ?_
  filter_upwards [b.read q q q p mirror] with w e
  rw [mirror_size] at e
  exact (read_norm q.1 l w P).le.trans e

lemma upper (h : Valid P) : Upper P := ⟨h.1,fun j => h.2 j 2⟩

theorem Stable.plane (u : Stable l E n) (s : Scalar l r) (h : Valid P) (q : Room P (2*n))
    (p : 0 ≤ H) (v : Full l P (2*n) (2*n) (2*n) H) :
    ‖InfiniteBox.gram l P P‖ ≤ (exp (6*E n)*H)^2 := by
  have w := pair_inj (upper h) (upper h)
  have t : Tendsto (fun k : ℕ => 2*(2^k*n)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))
    exact (Nat.le_mul_of_pos_right _ u.pos).trans (by omega)
  refine le_of_tendsto (((cube_limit s w).comp t).const_mul (InfiniteBox.sign P)).norm ?_
  filter_upwards [t.eventually (large_clear w)] with k f
  have b : 2*n ≤ 2*(2^k*n) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by positivity))
  exact pair_view l h (q.mono b) f (by positivity) (u.bound q p v k)

#print axioms pair_view
#print axioms upper
#print axioms Stable.plane

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
