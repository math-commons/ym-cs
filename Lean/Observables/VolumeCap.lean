import VolumeSigned

/-!
# A uniform envelope for every reflected subproduct on sufficiently large boxes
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

lemma signed_avg (P : Plan m) (l : ℕ) (w : Mesh 1) (e : Fin n ≃ T × Fin m) :
    avg w l P.labels (nodes w.sides w P) T =
      recordAt l w (signedCopies P (index e)) (signedTicks P (index e) w) := by
  rw [enumerate w l P.labels _ e]
  refine congrArg (Torus.moment w.a (beta 1 w.a) l w.ref (fun j => P.labels (e j).2)) ?_
  funext j k
  cases h : (e j).1.val k <;> simp [Board.site,nodes,signedTicks,index,h]

lemma all_caps (s : Scalar l r) (h : Valid P) (v : Growing φ G₁) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ j in φ, Cap (G₁ j) l P.labels (nodes (G₁ j).sides (G₁ j) P) H := by
  have b (T : Finset Vertex) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in φ,
        ‖avg (G₁ j) l P.labels (nodes (G₁ j).sides (G₁ j) P) T‖ ≤ C := by
    let e := (Fintype.equivFin (T × Fin m)).symm
    have i : Function.Injective (index e) := fun _ _ u =>
      e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst u)) (congrArg (@Prod.snd Vertex (Fin m)) u))
    simp_rw [signed_avg P l _ e]
    exact bounded_record s v (signed_injective h i) (signed_tracks h _ v)
  choose C a g using b
  refine ⟨∑ T, C T,sum_nonneg (fun T _ => a T),eventually_all.mpr ?_⟩
  intro T
  exact (g T).mono fun _ y => y.trans (single_le_sum (fun R _ => a R) (mem_univ T))

def deepBoxes : Filter (Mesh 1) :=
  comap (fun w => (w.a,Corner.Clover.minSide (lengths w))) ((𝓝 0) ×ˢ (atTop : Filter ℝ))

lemma deep_growing : Growing deepBoxes id := by
  have q : Tendsto (fun w => (w.a,Corner.Clover.minSide (lengths w))) deepBoxes
      ((𝓝 0) ×ˢ (atTop : Filter ℝ)) := tendsto_comap
  refine ⟨q.fst, fun i => tendsto_atTop_mono (fun w => ?_) q.snd⟩
  fin_cases i <;> simp [Corner.Clover.minSide]

theorem uniform_caps (s : Scalar l r) (h : Valid P) :
    ∃ H R : ℝ, 0 ≤ H ∧ ∀ A B D : Beam, R ≤ A.size → R ≤ B.size → R ≤ D.size →
      Holds l P A B D H := by
  obtain ⟨H,p,q⟩ := all_caps s h deep_growing
  obtain ⟨U,u,V,v,b⟩ := mem_prod_iff.mp (eventually_comap.mp q)
  obtain ⟨R,y⟩ := eventually_atTop.1 (show ∀ᶠ t in atTop, t ∈ V from v)
  refine ⟨H,R+1,p,fun A B D a c e => ?_⟩
  have w := tendsto_comap_iff.mp (rect_limit D A B BoxControl.shrinks)
  have f := tendsto_pi_nhds.mp w.snd_nhds
  have t := (f 0).min ((f 1).min (f 2))
  have g : R < min ((rect_size D A B) 0) (min ((rect_size D A B) 1) ((rect_size D A B) 2)) :=
    lt_min ((lt_add_one R).trans_le a)
      (lt_min ((lt_add_one R).trans_le c) ((lt_add_one R).trans_le e))
  filter_upwards [w.fst_nhds u,t.eventually (lt_mem_nhds g)] with z p₁ p₂
  exact b (Set.mk_mem_prod p₁ (y _ p₂.le)) (rectangle D A B z) rfl

#print axioms signed_avg
#print axioms all_caps
#print axioms deep_growing
#print axioms uniform_caps

end YMCS.Marked.InfiniteBox
