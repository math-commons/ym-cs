import SplitTolerance

/-!
# The six initial readings eventually satisfy the split test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

theorem late_split_signal (s : Scalar l r) (b : Survives l) (d : ℕ) (J : ℝ) (p : 0 < μ) :
    ∀ᶠ n in atTop, SplitSignal l n J (threshold d μ n) := by
  obtain ⟨x,h⟩ := (tests s).mp b
  have v := validPair x x
  have w := validPair (advance x 1) x
  obtain ⟨Y,g,y⟩ := octet_bound s v p d
  obtain ⟨X,k,z⟩ := octet_bound s w p d
  obtain ⟨ρ,_,q⟩ := infinite_words s
  have t := ((q _ v).1.dist (q _ w).1)
  have a := (y.add z).const_mul (splitCharge J)
  rw [zero_add,mul_zero] at a
  filter_upwards [g,k,a.eventually_lt t (dist_pos.mpr h)] with n i j r
  refine ⟨x,Y n,X n,i,j,?_⟩
  rw [mul_assoc,add_mul]
  exact r

theorem late_split_pass (f : Replicas.Profile l Z₀) (p : 0 < d) (u : 0 < μ)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (b : Survives l) (J : ℝ) :
    ∀ᶠ n in atTop, SplitPass l d n J (threshold d (μ/2) n) := by
  have s : Scalar l d := ⟨_,_,d,_,f,p,le_rfl,u,a⟩
  filter_upwards [late_count p u a,late_split_signal s b d J (half_pos u),
    eventually_gt_atTop 0] with n v w o
  have i : 0 < unitSize n := by unfold unitSize; positivity
  have j : 2*unitSize n ∈ Set.Icc (unitSize n) (4*unitSize n) :=
    ⟨by linarith only [i],by linarith only [i]⟩
  have h := v _ ⟨le_rfl,j.1⟩ _ j _ j
  exact split_strict f ((lt_of_le_of_lt (le_abs_self _) h).trans_le (by
    linarith only [sq_nonneg (threshold d (μ/2) n)])) w

#print axioms late_split_signal
#print axioms late_split_pass

end YMCS.Marked.InfiniteBox.FiniteRead
