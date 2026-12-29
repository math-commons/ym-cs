import SignedFiveFrozenResponse
/-! Deterministic bounds for the signed complement after fixing all noise links. -/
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

def patchFraction (o : ℕ+) := portion o / divisor (spanFine o)
def patchWidth (o : ℕ+) := spanFine o+1
def cutLevel (o : ℕ+) (q : Mesh 1) := MarkFlow.radius (cooling o q)
def noiseLevel (o : ℕ+) (q : Mesh 1) := portion o * cutLevel o q

structure Sound (k : ℤ) (q : Mesh 1) (o : ℕ+) (j : ℕ) (M : Shape) : Prop where
  fits : ∀ d, spanFine o+1 ≤ (Cells.fine o M d).val
  pos : 0 < cutLevel o q
  estimates : Responds (Cells.fine o M) q k (patchWidth o) (spanFine o) j o.val (patchFraction o)

theorem Sound.conditional (r₀ : Sound k q o j M) (h : ∀ x, Facial x (Y x))
    (p : ∀ x, Forces x (cutLevel o q) (Y x)) (S : Finset (Site M)) (W : Field M)
    (E : Finset (Site (Cells.fine o M))) (u : Site (Cells.fine o M) → Probe)
    (a : ∀ i ∈ E, block (spanFine o) 2 (u i)) :
    let D := dirtySet S W (noiseLevel o q)
    let T := fixedRead (beta 1 q.a) k (pass Y S).rest (inserted E u) W
    (quiet W (noiseLevel o q) → ‖T‖ ≤ surcharge q (patchWidth o) E.card * q.a^(j+1)) ∧
    ‖T‖ ≤ 4*surcharge q (patchWidth o) (E.card+D.card) := by
  have y := r₀.estimates M (seat o) (seat_inj o M) _
    (fun x => skipProbe (observed o W h x)) _ (by
      change portion o / _ * cutLevel o q ≤ portion o * cutLevel o q / _
      rw [div_mul_eq_mul_div])
    (observed_signal r₀.fits h p r₀.pos W)
    (fun i => skip_local (observed_local _ _ _ i))
    E u a (dirtySet S W (noiseLevel o q)) (clearSet S W (noiseLevel o q))
  dsimp only
  rw [fixed_rest (J:=inserted E u) _ _ _ _ (Complex.continuous_ofReal.measurable.comp (prod_meas E u))
    (inserted_small _ _),as_response q k o W (noiseLevel o q) h]
  exact ⟨fun b => by rw [dirty_none b]; exact y.1,y.2⟩

end YMCS.Marked.Shell.LocalPhase
end
