import Mathlib.Combinatorics.Pigeonhole
import SignedFiveColouring
/-! Extract a single aligned family from an arbitrary finite set of prescribed sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

def colours := Fintype.card ColourCode

theorem pick_colour (b : BigEnough N) (h : colours*d ≤ S.card) :
    ∃ (A : Finset (Site N)) (y : ColourCode), A ⊆ S ∧ A.card = d ∧
      Tiling N 0 (fun j : A => home j.val) ∧
      ∀ j : A, anchorSite N (radius 0) (home j.val) + tint N y = j.val := by
  have v : (univ : Finset ColourCode).card*d ≤ S.card := by rwa [card_univ]
  obtain ⟨y,_,p⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f:=shade)
    (fun _ _ => mem_univ _) univ_nonempty v
  obtain ⟨A,a,c⟩ := exists_subset_card_eq p
  have e (j : A) : shade j.val = y := (mem_filter.mp (a j.property)).2
  refine ⟨A,y,fun j u => (mem_filter.mp (a u)).1,c,⟨?_,fun _ => home_in b _⟩,?_⟩
  · intro i j t
    exact Subtype.ext (home_distinct ((e i).trans (e j).symm) t)
  intro j
  rw [← e j,rebuild_site]

end YMCS.Marked.Shell.LocalPhase
end
