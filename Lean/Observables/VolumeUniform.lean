import VolumeNearby

/-!
# Uniform tails for the plane value with controlled starting length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

variable {ξ : Locations m} {U : Set (Locations m)} {Y₀ : α → Locations m}

def fullCost (H : ℝ) (d : ℕ) (μ : ℝ) :=
  volumeConstant H d + volumeConstant H d * 8 / (1 - exp (-(μ/3)))

lemma volume_nn (H : ℝ) (d : ℕ) : 0 ≤ volumeConstant H d := by
  unfold volumeConstant
  positivity

lemma full_nn (H : ℝ) (d : ℕ) (v : 0 < μ) : 0 ≤ fullCost H d μ := by
  have a : 0 < 1 - exp (-(μ/3)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have := volume_nn H d
  unfold fullCost
  positivity

lemma PricedFrom.tail (k : PricedFrom Z₀ z d n μ M) (f : Replicas.Profile l Z₀)
    (s : Scalar l r) (j : 0 < d) (v : 0 < μ) (h : Valid P) (o : Room P n)
    (cap : Capped l P H M) (p : 0 ≤ H) :
    dist (view l P n n n) (plane l P) ≤
      volumeConstant H d * 8 / (1 - exp (-(μ/3))) * exp (-(μ/3))^n := by
  let t := exp (-(μ/3))
  let C := volumeConstant H d
  have a : 0 ≤ C := volume_nn H d
  have b : 0 < t := exp_pos _
  have g : t < 1 := exp_lt_one_iff.mpr (by linarith)
  let X (i : ℕ) := view l P (i+n) (i+n) (i+n)
  have y : Tendsto X atTop (𝓝 (plane l P)) := by
    obtain ⟨_,_,q⟩ := infinite_words s
    exact (tendsto_add_atTop_iff_nat n).2 (q P h).1
  have u (i : ℕ) : dist (X i) (X (i+1)) ≤ C*8*t^n * t^i := by
    have e : n ≤ i+n := Nat.le_add_left _ _
    have z : PricedFrom Z₀ z d (i+n) μ M := fun m w => k m (e.trans w)
    have w := o.mono e
    unfold X
    rw [show i+1+n=i+n+1 by omega,dist_comm,mul_assoc (C*8),← pow_add,add_comm n i]
    exact (z.compare f j h w cap p (next_box w.1).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (next_box w.1).2 a)
        (pow_nonneg b.le _))
  have w := dist_le_of_le_geometric_of_tendsto _ _ g u y 0
  simpa only [X,t,C,zero_add,pow_zero,mul_one,div_mul_eq_mul_div] using w

theorem PricedFrom.total (k : PricedFrom Z₀ z d n μ M) (f : Replicas.Profile l Z₀)
    (s : Scalar l r) (j : 0 < d) (v : 0 < μ) (h : Valid P) (o : Room P n)
    (cap : Capped l P H M) (p : 0 ≤ H) (i : ∀ e, length n < L e) :
    dist (physical l P L) (plane l P) ≤
      fullCost H d μ * relativeVolume L (length n) * exp (-(μ/3))^n := by
  have w : 0 < 1 - exp (-(μ/3)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have := volume_nn H d
  rw [fullCost,add_mul,add_mul]
  refine (dist_triangle _ (view l P n n n) _).trans (add_le_add
    (k.compare f j h o cap p i) ((k.tail f s j v h o cap p).trans ?_))
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (relative_ge (BoxControl.positive o.1)
      (fun e => (i e).le))) (by positivity)

#print axioms volume_nn
#print axioms full_nn
#print axioms PricedFrom.tail
#print axioms PricedFrom.total

end YMCS.Marked.InfiniteBox
