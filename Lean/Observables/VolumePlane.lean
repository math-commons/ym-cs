import VolumeRate

/-!
# Summing successive cube errors with the very same exponent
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

def PlaneVolume (l : ℕ) (P : Plan m) (μ C : ℝ) :=
  ∀ᶠ n in atTop, ∀ L : Period, (∀ i, length n < L i) →
    dist (physical l P L) (plane l P) ≤
      C * relativeVolume L (length n) * exp (-(μ/3))^n

theorem CompareVolume.plane_bound (u : CompareVolume l P μ C) (g : 0 < μ) (p : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ PlaneVolume l P μ D := by
  let t := exp (-(μ/3))
  have i : 0 < t := exp_pos _
  have j : t < 1 := exp_lt_one_iff.mpr (by linarith)
  have a : ∀ᶠ n in atTop, dist (view l P n n n) (view l P (n+1) (n+1) (n+1)) ≤
      C*8*t^n := by
    filter_upwards [u,eventually_gt_atTop 0] with n q e
    rw [dist_comm]
    exact (q _ (next_box e).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (next_box e).2 p)
        (pow_nonneg i.le n))
  obtain ⟨z,y,b⟩ := geometric (f:=fun n => view l P n n n) j a
  have e : plane l P = z := y.limUnder_eq
  have v : 0 < 1-t := sub_pos.mpr j
  refine ⟨C+C*8/(1-t),by positivity,?_⟩
  filter_upwards [u,b,eventually_gt_atTop 0] with n q r o L h
  rw [e,add_mul,add_mul]
  refine (dist_triangle _ (view l P n n n) _).trans (add_le_add (q L h) (r.trans ?_))
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (relative_ge (BoxControl.positive o)
      (fun i => (h i).le))) (by positivity)

theorem plane_volume (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) (h : Function.Injective P.pos) :
    ∃ C : ℝ, 0 ≤ C ∧ PlaneVolume l P μ C := by
  have y := moved h
  obtain ⟨_,b,t⟩ := compare_volume f g j v y
  obtain ⟨C,p,u⟩ := t.plane_bound v b
  refine ⟨C,p,?_⟩
  filter_upwards [u,y.rooms] with n q o L a
  have w := (shift_clear ..).mp (o.larger y a).clear
  rw [translation l w (offset P),plane_translate l h (offset P)]
  exact q L a

#print axioms CompareVolume.plane_bound
#print axioms plane_volume

end YMCS.Marked.InfiniteBox
