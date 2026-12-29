import SignedFiveCoreFact
/-! Enforce the exact noise guard even when several of the clipped sites overlap. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Torus.Vacuum.Slice
variable {B : ℝ}

def guardedTests (o : ℕ+) (t : ℝ) (W : Field M) :=
  if quiet W t then keepAffected o t W else fun _ => zeroTest

lemma spoiled_nonempty (o : ℕ+) (a : ρ ≤ t) (v : ¬ quiet W t) : (spoiled o W ρ).Nonempty := by
  have h : ¬ quiet W ρ := fun d => v fun i => (d i).trans a
  obtain ⟨i,b⟩ := card_pos.mp (not_quiet h)
  have x : i.1 ∈ affected W ρ := mem_union_left _ (mem_image_of_mem _ b)
  exact ⟨_,mem_image_of_mem (seat o) (mem_inter.mpr ⟨mem_univ _,x⟩)⟩

lemma guarded_local (o : ℕ+) (W : Field M) (t : ℝ) (i : Site (Cells.fine o M)) :
    block (spanFine o) 2 (guardedTests o t W i) := by
  unfold guardedTests
  split
  · by_cases b : ∃ x, seat o x = i
    · obtain ⟨x,rfl⟩ := b
      rw [keepAffected,spread_at (seat_inj _ _)]
      exact skip_local (observed_local _ _ _ _)
    rw [keepAffected,spread,Function.extend_apply' _ _ _ b]
    exact fun _ _ _ => rfl
  exact fun _ _ _ => rfl

lemma guard_exact (U : Field (Cells.fine o M)) (W : Field M) (B : ℝ)
    (b : 0 ≤ MarkFlow.radius B) (a : ρ ≤ MarkFlow.radius B) :
    (coreCut o M B).accept U (W * Vacuum.predict o M U) =
    gathered id (spoiled o W ρ) (guardedTests o (MarkFlow.radius B) W) U *
      bypass id univ (jointAlarm o (MarkFlow.radius B) ρ W) U := by
  rw [core_fact _ _ _ b,guardedTests]
  split
  · exact (combine_clean _ _ b _ _).symm
  next h =>
    obtain ⟨i,g⟩ := spoiled_nonempty o a h
    have y : gathered id (spoiled o W ρ) (fun _ => zeroTest) U = 0 :=
      prod_eq_zero g rfl
    rw [y,zero_mul]

end YMCS.Marked.Shell.LocalPhase
end
