import LayerSwitch

/-!
# The single-insertion estimate that suffices for the physical continuum target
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


lemma steps_next (l : ℕ+) (j : ℕ) (M : Shape) :
    meshSteps l (j+1) M = Cells.fine l (meshSteps l j M) := by
  funext i
  apply Subtype.ext
  change (M i).val*l.val^(j+1) = l.val*((M i).val*l.val^j)
  rw [pow_succ];ring

def singleStep (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n) (P : Fin n → Label)
    (u : ℝ × ℕ) (j : ℕ) (i : Fin n) :=
  stepPrice l τ k (meshSteps l j M) A P (u.1*l.val^j) (u.2-(j+1)) i

theorem single_sum (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) (p : j < u.2) :
    ∑ i, singleStep l τ k M A P u j i = changeAt l τ k M A P u j := by
  unfold singleStep
  rw [step_eq,changeAt,stage,stage,rephase,rephase,steps_next]
  have h : u.1 * (l.val:ℝ)^(j+1) = l.val * (u.1*l.val^j) := by rw [pow_succ];ring
  rw [h,show u.2-(j+1)+1 = u.2-j by omega]

def SingleControl (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ (e : ℕ → ℝ) (J : ℕ), Summable e ∧ ∀ᶠ u in band F, ∀ j : ℕ, J ≤ j → j < u.2 →
    ∀ i, ‖singleStep l τ k M A P u j i‖ ≤ e j

lemma SingleControl.step (c : SingleControl l τ k M A P F) :
    StepControl l τ k M A P F := by
  obtain ⟨e,J,t,v⟩ := c
  refine ⟨fun j => (n:ℝ)*e j,J,t.mul_left _,?_⟩
  filter_upwards [v] with u z j g d
  rw [← single_sum _ _ _ _ _ _ _ _ d]
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => z j g d i).trans_eq (by simp))

def SingleTests (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  LocalTests (fun _ => SingleControl l τ k)

theorem SingleTests.step (c : SingleTests l τ k) : StepTests l τ k := by
  intro n r P
  obtain ⟨b,p,w⟩ := c n r P
  exact ⟨b,p,fun M g F f o A h => (w M g F f o A h).step⟩

theorem single_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      SingleTests l τ k.natAbs → SingleTests m τ k.natAbs →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R := by
  obtain ⟨L,u⟩ := late_construction ht
  exact ⟨L,fun l m o w a b e f r k c d =>
    u l m o w a b e f r k c.step.late d.step.late⟩

#print axioms steps_next
#print axioms single_sum
#print axioms SingleControl.step
#print axioms SingleTests.step
#print axioms single_construction

end YMCS.Marked.XJ.Match.Compatible
