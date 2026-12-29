import MatchedRank

/-!
# Separated configurations and the reflected points are stable under small motions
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
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}

lemma nearby_injective (h : Function.Injective ξ) :
    ∀ᶠ y in 𝓝 ξ, Function.Injective y := by
  have v : ∀ᶠ y in 𝓝 ξ, ∀ i j, y i = y j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    have t : Tendsto (fun y : Locations m => y i-y j) (𝓝 ξ) (𝓝 (ξ i-ξ j)) :=
      ((continuous_apply i).sub (continuous_apply j)).continuousAt
    exact (t.eventually_ne (sub_ne_zero.mpr (fun u => e (h u)))).mono fun y a b =>
      (a (sub_eq_zero.mpr b)).elim
  exact v.mono fun _ y _ _ => y _ _

lemma nearby_room (p : Fin m → Label) (h : Room ⟨p,ξ⟩ n) :
    ∀ᶠ y in 𝓝 ξ, Room ⟨p,y⟩ n := by
  refine (Eventually.of_forall fun _ => h.1).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  have t : Tendsto (fun y : Locations m => y i j) (𝓝 ξ) (𝓝 (ξ i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tendsto_id i) j
  exact (t.eventually (lt_mem_nhds (h.2 i j).1)).and (t.eventually (gt_mem_nhds (h.2 i j).2))

lemma nearby_stencil (p : Fin m → Label) (L : Period) (F : Fin n → Vertex × Fin m)
    (ξ : Locations m) :
    Tendsto (fun y => stencil ⟨p,y⟩ L F) (𝓝 ξ) (𝓝 (stencil ⟨p,ξ⟩ L F)) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_)
  have t : Tendsto (fun y : Locations m => y (F i).2 j/L j)
      (𝓝 ξ) (𝓝 (ξ (F i).2 j/L j)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp tendsto_id (F i).2) j).div_const _
  cases h : (F i).1 j
  · simpa only [posAt,h,Bool.false_eq_true,if_false] using t
  simpa only [posAt,h,if_true] using t.const_sub 1

#print axioms nearby_injective
#print axioms nearby_room
#print axioms nearby_stencil

end YMCS.Marked.InfiniteBox
