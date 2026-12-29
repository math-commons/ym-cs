import GroundSchedule

/-!
# A uniform bound for the price of changing a finite lattice time period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}

def pop (β : ℝ) (l a b n : ℕ) :=
  exp (residual (fun m => Stress.leafLog β l m a b) (Stress.bareList l β a b) n)

lemma pop_pos (β : ℝ) (l a b n : ℕ) : 0 < pop β l a b n := exp_pos _

lemma pop_one (v : 0 ≤ β) (l a b : ℕ) (j : 2 ≤ n) : 1 ≤ pop β l a b n :=
  one_le_exp_iff.mpr (residual_nn (Stress.bare_valid _ _ _ v) j)

lemma pop_anti (v : 0 ≤ β) (l a b : ℕ) (j : 2 ≤ m) (t : m ≤ n) :
    pop β l a b n ≤ pop β l a b m :=
  exp_le_exp.mpr (residual_anti (Stress.bare_valid _ _ _ v) j t)

lemma pop_mass (v : 0 ≤ β) (l a b r s : ℕ) :
    pop β l a b (side r s) = mass β l a b r s /
      exp ((side r s:ℝ)*log (Stress.bareList l β a b 0)) := by
  rw [pop,Slab.AlongTime.residual,exp_sub,Stress.leafLog,exp_log (strict_trace _ v _).2]
  rfl

lemma pop_ratio (v : 0 ≤ β) (l a b r s : ℕ) :
    LengthChange.price β l a b r s =
      pop β l a b (side r r) * pop β l a b (side s s) / pop β l a b (side r s)^2 - 1 := by
  rw [LengthChange.price,pop_mass v,pop_mass v,pop_mass v,div_mul_div_comm,div_pow,
    ← exp_add,sq (exp _),← exp_add,show (side r r:ℝ)*log (Stress.bareList l β a b 0) +
      (side s s:ℝ)*log (Stress.bareList l β a b 0) =
      (side r s:ℝ)*log (Stress.bareList l β a b 0) +
      (side r s:ℝ)*log (Stress.bareList l β a b 0) by simp [LengthChange.side];ring,
    div_div_div_cancel_right₀ (exp_pos _).ne']

theorem pop_bound (v : 0 ≤ β) (l a b : ℕ) (j : r ≤ s) :
    LengthChange.price β l a b r s ≤ pop β l a b (side r r) / pop β l a b (side r s) - 1 := by
  rw [pop_ratio v]
  have i := pop_pos β l a b (side r s)
  refine sub_le_sub ?_ le_rfl
  rw [sq,← div_div,div_le_div_iff_of_pos_right i]
  exact (div_le_iff₀ i).mpr (mul_le_mul_of_nonneg_left
    (pop_anti v l a b (by unfold LengthChange.side;omega : 2 ≤ side r s) (by unfold LengthChange.side;omega))
    (pop_pos ..).le)

#print axioms pop_pos
#print axioms pop_one
#print axioms pop_anti
#print axioms pop_mass
#print axioms pop_ratio
#print axioms pop_bound

end YMCS.Marked.InfiniteBox.Cylinder
