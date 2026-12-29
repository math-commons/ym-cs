import LatticeRatesAll
import ReadSignal

/-!
# Reordering and cyclic symmetry of separated plane moments
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}

lemma reorder_fixed (l : ℕ) (a : Clear P L) (b : Clear D L)
    (e : Fin m ≃ Fin n) (f : ∀ j, P.labels j = D.labels (e j)) (g : ∀ j, P.pos j = D.pos (e j)) :
    physical l P L = physical l D L := by
  haveI := BoxControl.fine_live
  obtain ⟨G,u,q,h⟩ := shapes a.1
  have v := placed_limit l a u q h (round_tracks P)
  have z := placed_limit l b u q h (round_tracks D)
  refine tendsto_nhds_unique (v.congr fun w => ?_) z
  unfold placed Torus.moment
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => Fintype.prod_equiv e _ _ ?_)
  intro j
  simp only [round,g j,f j]

theorem reorder (l : ℕ) (a : Function.Injective P.pos) (b : Function.Injective D.pos)
    (e : Fin m ≃ Fin n) (f : ∀ j, P.labels j = D.labels (e j)) (g : ∀ j, P.pos j = D.pos (e j)) :
    plane l P = plane l D := by
  have h : (fun n => view l P n n n) =ᶠ[atTop] fun n => view l D n n n :=
    ((large_clear a).and (large_clear b)).mono fun _ w => reorder_fixed l w.1 w.2 e f g
  unfold plane limUnder
  rw [Filter.map_congr h]

lemma spin_inj (h : Function.Injective P.pos) : Function.Injective (spin P).pos := by
  intro i j e
  apply h
  funext k
  obtain ⟨a,rfl⟩ := cyc.surjective k
  exact congrFun e a

theorem rotate_plane (l : ℕ) (h : Function.Injective P.pos) : plane l (spin P) = plane l P := by
  have w := moved h
  let B := shift P (offset P)
  have v : (fun n => view l (spin B) n n n) =ᶠ[atTop] fun n => view l B n n n :=
    w.rooms.mono fun _ e => view_cycle l w e e e
  rw [plane_translate l (spin_inj h) (offset P ∘ cyc),plane_translate l h (offset P)]
  change plane l (spin B) = plane l B
  unfold plane limUnder
  rw [Filter.map_congr v]

#print axioms reorder_fixed
#print axioms reorder
#print axioms spin_inj
#print axioms rotate_plane

end YMCS.Marked.InfiniteBox.Elementary
