import PairCascade

/-!
# Uniform control of the plane squared norm by two finite cubes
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

lemma clear_mirror (h : Valid P) (q : Room P n) :
    Clear (pair P P) (periods n n n) := by
  have t := q.1
  have v : InfiniteBox.Fits P ((n:ℝ)/3) := by
    refine ⟨by positivity,upper h,fun j i => ?_⟩
    rw [abs_of_pos (q.2 j i).1]
    exact (q.2 j i).2
  have e : periods n n n = sides ((n:ℝ)/3) := by
    funext j
    fin_cases j <;> change 2*(n:ℝ)/3=2*((n:ℝ)/3) <;> ring
  rw [e]
  exact v.clear v

lemma read_cube (l : ℕ) (h : Valid P) (q : Room P n) :
    Tendsto (cubePair l P n) BoxControl.fine (𝓝 (pairView l P n)) :=
  pair_limit l h q.1 (clear_mirror h q)

theorem Chain.bridge (u : Chain l J E n) (s : Scalar l r) (h : Valid P) (g : Room P n)
    (p : 0 ≤ H) (x : Full l P n n n H) :
    |pairView l P (2*n) - ‖InfiniteBox.gram l P P‖| ≤ 2*cost J*E n*H^2 := by
  haveI := BoxControl.fine_live
  have b := pair_inj (upper h) (upper h)
  have t : Tendsto (fun k : ℕ => 2*(2^k*n)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))
    exact (Nat.le_mul_of_pos_right _ g.1).trans (by omega)
  have z := ((cube_limit s b).comp t).const_mul (InfiniteBox.sign P)
  apply le_of_tendsto ((z.norm.const_sub (pairView l P (2*n))).abs)
  refine .of_forall fun k => ?_
  have y : n ≤ 2*(2^k*n) := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^k)).trans
    (by omega)
  exact le_of_tendsto (((read_cube l h (g.mono (by omega : n ≤ 2*n))).sub
    (read_cube l h (g.mono y))).abs) (u.cascade g p x k)

#print axioms clear_mirror
#print axioms read_cube
#print axioms Chain.bridge

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
