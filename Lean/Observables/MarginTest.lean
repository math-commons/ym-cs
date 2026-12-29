import MarginGrids
import LayerBound

/-!
# Reduction to one signed insertion in a well separated regular box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open YMCS.Torus.Cells
variable {s : ℝ} {I : Laws (Cells.fine l M)}


def RegularTests (T : (n : ℕ) → Shape → Locations n → (Fin n → Label) → ℝ → Prop) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧
    ∀ M : Shape, (∀ i, 2 ≤ (M i).val) → ∀ F : ℝ, 0 < F →
      (∀ i, periods M F i < b) → ∀ A : Locations n,
      (periods M F,A) ∈ separated n → Balanced (periods M F,A) → T n M A P F

lemma change_iff_near (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val) :
    RegularTests (fun _ => ChangesConverge l τ k) ↔ NearCubes l k := by
  constructor
  · intro c n r P
    obtain ⟨b,d,y⟩ := c n r P
    refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
    intro M u F f h A z t
    exact (changes_iff_grid g v a f (fun i => (lt_min_iff.mp (h i)).2) u A P).mp
      (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z t)
  intro c n r P
  obtain ⟨b,d,y⟩ := c n r P
  refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
  intro M u F f h A z t
  exact (changes_iff_grid g v a f (fun i => (lt_min_iff.mp (h i)).2) u A P).mpr
    (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z t)

theorem regular_change_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ {g R : ℝ}, 0 < g → 0 < R →
      (FixedTorusLimit g k R ↔ RegularTests (fun _ => ChangesConverge l τ k.natAbs) ∧
        RegularTests (fun _ => ChangesConverge m τ k.natAbs)) := by
  obtain ⟨L,u⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l m o w a b e f r k g R p q
  obtain ⟨_,c,y⟩ := u l o a e k.natAbs
  obtain ⟨_,d,z⟩ := u m w b f k.natAbs
  rw [change_iff_near y c (by omega),change_iff_near z d (by omega),
    near_construction k p q (by omega) o (by omega) r]



def RegularSingle (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  RegularTests (fun _ => SingleControl l τ k)

lemma RegularSingle.near (g : ObservedTheory l τ k V) (v : 0 < V) (a : 1 < l.val)
    (c : RegularSingle l τ k) : NearCubes l k := by
  intro n r P
  obtain ⟨b,d,y⟩ := c n r P
  refine ⟨min b (min 1 V),lt_min d (lt_min one_pos v),?_⟩
  intro M u F f h A z t
  exact (y M u F f (fun i => (lt_min_iff.mp (h i)).1) A z t).step.late.grid g v a f
    (fun i => (lt_min_iff.mp (h i)).2) u

theorem regular_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      RegularSingle l τ k.natAbs → RegularSingle m τ k.natAbs →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := fixed_observation ht
  refine ⟨L,?_⟩
  intro l m o w a b e f r k c d g R p q
  obtain ⟨_,v,y⟩ := u l o a e k.natAbs
  obtain ⟨_,z,t⟩ := u m w b f k.natAbs
  exact (near_construction k p q (by omega) o (by omega) r).mpr
    ⟨c.near y v (by omega),d.near t z (by omega)⟩

#print axioms change_iff_near
#print axioms regular_change_construction
#print axioms RegularSingle.near
#print axioms regular_construction

end YMCS.Marked.XJ.Match.Compatible
