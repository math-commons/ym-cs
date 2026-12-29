import SplitOctet

/-!
# The recurring unmarked comparisons at all dyadic scales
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

theorem late_split_sides (f : Replicas.Profile l Z₀) (p : 0 < d) (u : 0 < μ)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (j : 1 ≤ J) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      LimitsAt l d (2^k*n) (toleranceAt J (threshold d (μ/2) n) k ^ 2/64) := by
  obtain ⟨N,w⟩ := eventually_atTop.mp (late_count p u a)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N,
    threshold_scale j (half_pos u) d] with n v h g
  intro k
  let m := 2^k*n
  have l : n ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  have o := v.trans_le l
  have b := w m (h.trans l)
  have i : 0 < unitSize m := by unfold unitSize; positivity
  have t : 2*unitSize m ∈ Set.Icc (unitSize m) (2*unitSize m) :=
    ⟨by linarith only [i],le_rfl⟩
  have x : unitSize m ∈ Set.Icc (unitSize m) (4*unitSize m) :=
    ⟨le_rfl,by linarith only [i]⟩
  have y : 2*unitSize m ∈ Set.Icc (unitSize m) (4*unitSize m) :=
    ⟨t.1,by linarith only [i]⟩
  have z : 2*(2*unitSize m) ∈ Set.Icc (unitSize m) (4*unitSize m) :=
    ⟨by linarith only [i],by linarith only [i]⟩
  have q : threshold d (μ/2) m^2 ≤ toleranceAt J (threshold d (μ/2) n) k ^ 2 :=
    pow_le_pow_left₀ (threshold_pos ..).le (g k) 2
  apply strict_sides f o
  · linarith only [(abs_lt.mp (b _ t _ x _ y)).1,q]
  linarith only [(abs_lt.mp (b _ t _ z _ x)).1,q]

#print axioms late_split_sides

end YMCS.Marked.InfiniteBox.FiniteRead
