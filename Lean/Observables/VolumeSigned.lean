import VariationVolume

/-!
# Bounded marked readings for reflected copies in boxes of unrestricted aspect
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

lemma bounded_record (s : Scalar l r) (v : Growing φ G₁)
    (i : Function.Injective P.pos) (b : Corner.Clover.Tracks φ G₁ P Z₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in φ, ‖recordAt l (G₁ j) P (Z₁ j)‖ ≤ C := by
  let U := shift P (offset P)
  let J : Batch Unit := ⟨fun _ => m,fun _ => U,fun _ => 1⟩
  let Y : α → J.Sites := fun j _ => Corner.Clover.tickShift (G₁ j) (Z₁ j) (offset P)
  have h : J.Follows φ G₁ Y := fun _ => b.shift v.1 _
  have a := moved i
  have q : J.Positive := ⟨fun _ => a.1,fun d _ j => a.2 j d⟩
  let D := ‖J.eight.limit l‖ * Corner.Clover.scaleCost r
  have y : 0 ≤ D := by unfold D Corner.Clover.scaleCost; positivity
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h.eventually_lt v q s (lt_add_one D)] with j e
  have f : J.lattice (Y j) (G₁ j) l = recordAt l (G₁ j) P (Z₁ j) := by
    rw [← Corner.Clover.record_shift l _ _ _ (offset P)]
    simp only [Batch.lattice, Batch.measure, J, Fintype.sum_unique,one_mul]
    rfl
  rw [f] at e
  by_cases p : ‖recordAt l (G₁ j) P (Z₁ j)‖ ≤ 1
  · linarith
  exact (le_self_pow₀ (le_of_not_ge p) (by decide : (8:ℕ) ≠ 0)).trans e.le

def signedCopies (P : Plan m) (F : Fin n → Vertex × Fin m) : Plan n :=
  ⟨fun j => P.labels (F j).2,
    fun j d => if (F j).1 d then -P.pos (F j).2 d else P.pos (F j).2 d⟩

def signedTicks (P : Plan m) (F : Fin n → Vertex × Fin m) (w : Mesh 1) (j : Fin n) (d : Axis) : ℤ :=
  let i : ℤ := Shell.blocks (P.pos (F j).2 d) w
  if (F j).1 d then -i-1 else i

lemma signed_injective (h : Valid P) (i : Function.Injective F) :
    Function.Injective (signedCopies P F).pos := by
  intro j k e
  have a (d) : (F j).1 d = (F k).1 d ∧ P.pos (F j).2 d = P.pos (F k).2 d := by
    have t := congrFun e d
    simp only [signedCopies] at t
    cases x : (F j).1 d <;> cases y : (F k).1 d <;>
      simp [x,y] at t ⊢ <;> linarith [h.2 (F j).2 d,h.2 (F k).2 d]
  exact i (Prod.ext (funext fun d => (a d).1) (h.1 (funext fun d => (a d).2)))

lemma signed_tracks (h : Valid P) (F : Fin n → Vertex × Fin m)
    (v : Growing φ G₁) :
    Corner.Clover.Tracks φ G₁ (signedCopies P F) (signedTicks P F ∘ G₁) := by
  intro j d
  have t := Shell.block_length v.1 (h.2 (F j).2 d)
  cases e : (F j).1 d
  · simpa only [signedCopies, Function.comp_apply,signedTicks,e,Bool.false_eq_true,if_false,
      Int.cast_natCast] using t
  simpa only [signedCopies, Function.comp_apply,signedTicks,e,if_true,Int.cast_sub,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,mul_sub,mul_neg,mul_one,sub_zero] using t.neg.sub v.1

#print axioms bounded_record
#print axioms signed_injective
#print axioms signed_tracks

end YMCS.Marked.InfiniteBox
