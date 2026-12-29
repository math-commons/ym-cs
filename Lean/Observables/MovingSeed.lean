import MovingRoom

/-!
# One common starting bound for a neighborhood of separated placements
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

lemma nearby_inside (p : Fin m → Label) (h : Function.Injective ξ) (q : Room ⟨p,ξ⟩ n) :
    ∀ᶠ y in 𝓝 ξ, Inside ⟨p,y⟩ (periods n n n) := by
  filter_upwards [nearby_room p q,nearby_injective h] with y v g
  exact inside ⟨g,fun i j => (v.2 i j).1⟩ v v v

lemma nearby_copy (l : ℕ) (p : Fin m → Label) (h : Function.Injective ξ)
    (q : Room ⟨p,ξ⟩ n) (T : Finset Vertex) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 ξ, ∀ᶠ w in BoxControl.fine,
      ‖observation l ⟨p,y⟩ n n n T w‖ ≤ C := by
  let E := (Fintype.equivFin (T × Fin m)).symm
  have i : Function.Injective (index E) := fun _ _ e =>
    E.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd Vertex (Fin m)) e))
  let F := Torus.Continuum.correlation one_pos (l:ℤ) one_pos (fun j => p (E j).2)
  let S (y : Locations m) := stencil ⟨p,y⟩ (periods n n n) (index E)
  have b := nearby_inside p h q
  have t : Tendsto S (𝓝 ξ) (𝓝[separated _] (S ξ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨nearby_stencil p _ _ _,b.mono fun _ d => stencil_ok d i⟩
  have f := Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos (fun j => p (E j).2)
  have g : Tendsto (fun y => F (S y)) (𝓝 ξ) (𝓝 (F (S ξ))) :=
    (f.1 (S ξ) (stencil_ok b.self_of_nhds i)).tendsto.comp t
  refine ⟨‖F (S ξ)‖+1,by positivity,?_⟩
  filter_upwards [b,g.norm.eventually (gt_mem_nhds (lt_add_one _))] with y d a
  have v : Tendsto (rectangle (arm q.1) (arm q.1) (arm q.1)) BoxControl.fine
      (approach thermalNode (periods n n n)) := rect_limit _ _ _ BoxControl.shrinks
  have z := (f.2 _ (stencil_ok d i)).2.comp (positions_limit d v (fun _ => rfl) (index E))
  have e : Tendsto (observation l ⟨p,y⟩ n n n T) BoxControl.fine (𝓝 (F (S y))) :=
    z.congr fun w => (enumerate w l p (nodes (dim3 w n n n) w ⟨p,y⟩) E).symm
  exact (e.norm.eventually (gt_mem_nhds a)).mono fun _ o => le_of_lt o

theorem nearby_seed (l : ℕ) (p : Fin m → Label) (h : Function.Injective ξ)
    (q : Room ⟨p,ξ⟩ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 ξ, Envelope l ⟨p,y⟩ n n n C := by
  choose C b t using nearby_copy l p h q
  refine ⟨∑ T, C T,sum_nonneg fun _ _ => b _,?_⟩
  filter_upwards [eventually_all.mpr t] with y v
  apply eventually_all.mpr
  intro T
  exact (v T).mono fun _ r => r.trans (single_le_sum (f:=C) (fun i _ => b i) (mem_univ T))

#print axioms nearby_inside
#print axioms nearby_copy
#print axioms nearby_seed

end YMCS.Marked.InfiniteBox
