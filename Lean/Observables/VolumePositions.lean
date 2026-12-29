import VolumePhysical

/-!
# Moving all reflected copies together at arbitrary mesh spacings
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

lemma blocks_move {f : α → ℝ} {x : ℝ} (i : 0 < x)
    (v : Tendsto (fun j => (G₁ j).a) φ (𝓝 0)) (u : Tendsto f φ (𝓝 x)) :
    Tendsto (fun j => (G₁ j).a * Shell.blocks (f j) (G₁ j)) φ (𝓝 x) := by
  have b := u.add v
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u b (.of_forall fun j => ?_) ?_
  · have e := (div_lt_iff₀ (G₁ j).pos).mp (Nat.lt_floor_add_one (f j / (G₁ j).a))
    simpa only [Shell.blocks,Nat.cast_add,Nat.cast_one,mul_comm (G₁ j).a] using e.le
  filter_upwards [u.eventually (lt_mem_nhds i)] with j e
  have a := (le_div_iff₀ (G₁ j).pos).mp
    (Nat.floor_le (div_nonneg e.le (G₁ j).pos.le))
  simp only [Shell.blocks,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  linarith

lemma running_ticks (h : Valid ⟨p,ξ⟩) (F : Fin n → Vertex × Fin m) (v : Growing φ G₁)
    (u : Tendsto Y₀ φ (𝓝 ξ)) :
    Corner.Clover.Tracks φ G₁ (signedCopies ⟨p,ξ⟩ F)
      (fun j => signedTicks ⟨p,Y₀ j⟩ F (G₁ j)) := by
  intro j d
  have t := blocks_move (h.2 (F j).2 d) v.1
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp u (F j).2) d)
  cases e : (F j).1 d
  · simpa only [signedCopies,signedTicks,e,Bool.false_eq_true,if_false,Int.cast_natCast] using t
  simpa only [signedCopies,signedTicks,e,if_true,Int.cast_sub,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,mul_sub,mul_neg,mul_one,sub_zero] using t.neg.sub v.1

theorem running_caps (s : Scalar l r) (h : Valid ⟨p,ξ⟩) (v : Growing φ G₁)
    (u : Tendsto Y₀ φ (𝓝 ξ)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ j in φ,
      Cap (G₁ j) l p (nodes (G₁ j).sides (G₁ j) ⟨p,Y₀ j⟩) H := by
  have b (T : Finset Vertex) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in φ,
        ‖avg (G₁ j) l p (nodes (G₁ j).sides (G₁ j) ⟨p,Y₀ j⟩) T‖ ≤ C := by
    let e := (Fintype.equivFin (T × Fin m)).symm
    have i : Function.Injective (index e) := fun _ _ a =>
      e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst a)) (congrArg (@Prod.snd Vertex (Fin m)) a))
    obtain ⟨C,c,y⟩ := bounded_record s v (signed_injective h i) (running_ticks h _ v u)
    refine ⟨C,c,y.mono fun j a => ?_⟩
    rw [← show _ = p from (rfl : (⟨p,Y₀ j⟩ : Plan m).labels = p),signed_avg _ l _ e]
    exact a
  choose C a g using b
  refine ⟨∑ T, C T,sum_nonneg (fun T _ => a T),eventually_all.mpr ?_⟩
  intro T
  exact (g T).mono fun _ y => y.trans (single_le_sum (fun R _ => a R) (mem_univ T))

#print axioms blocks_move
#print axioms running_ticks
#print axioms running_caps

end YMCS.Marked.InfiniteBox
