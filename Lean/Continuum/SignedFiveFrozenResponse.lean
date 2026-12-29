import SignedFiveFrozenPass
/-! Transfer the two deterministic bounds to the common noise representation. -/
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

lemma as_response (q : Mesh 1) (k : ℤ) (o : ℕ+) (W : Field M) (ρ : ℝ)
    (h : ∀ x, Facial x (Y x)) (S : Finset (Site M))
    (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe) :
    fixedRead (beta 1 q.a) k (pass Y S) (inserted E u) W =
      response q k (seat o) (dirtySet S W ρ) (clearSet S W ρ)
        (observed o (clipField W ρ) h) (fun x => skipProbe (observed o W h x)) E u := by
  rw [fixedRead,response]
  congr 1
  funext U
  rw [frozen,split_noise o W ρ h S U]

lemma dirty_none (h : quiet W ρ) (S : Finset (Site M)) :
    dirtySet S W ρ = ∅ := by
  have a : rough W ρ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun e b => (not_lt_of_ge (h e)) (mem_filter.mp b).2
  simp [dirtySet,affected,a]

lemma observed_signal (b : ∀ d, spanFine o+1 ≤ (Cells.fine o M d).val)
    (h : ∀ x, Facial x (Y x)) (p : ∀ x, Forces x t (Y x)) (g : 0 < t)
    (W : Field M) (x : Site M) :
    PatchSignal (spanFine o+1) (spanFine o) (portion o*t/divisor (spanFine o))
      (observed o (clipField W (portion o*t)) h x) := by
  have v := mul_pos (portion_pos o) g
  exact patch_of_rare b _ ((p x).frozen_rare g.le (clip_quiet W v.le)) v 0

end YMCS.Marked.Shell.LocalPhase
end
