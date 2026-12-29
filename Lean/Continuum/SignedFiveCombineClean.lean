import SignedFiveBlendGate
/-! The exact product of fine and output passing tests with the common noise held fixed. -/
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

def unspoiled (o : ℕ+) (W : Field M) (ρ : ℝ) := (clearSet univ W ρ).image (seat o)
def spoiled (o : ℕ+) (W : Field M) (ρ : ℝ) := (dirtySet univ W ρ).image (seat o)

def jointAlarm (o : ℕ+) (t ρ : ℝ) (W : Field M) :=
  blendGate t (unspoiled o W ρ)
    (spread (seat o) (observed o (clipField W ρ) (outer_facial M t)))

def keepAffected (o : ℕ+) (t : ℝ) (W : Field M) :=
  spread (seat o) (fun i => skipProbe (observed o W (outer_facial M t) i))

lemma combine_clean (o : ℕ+) (W : Field M) (b : 0 ≤ t) (ρ : ℝ)
    (U : Field (Cells.fine o M)) :
    gathered id (spoiled o W ρ) (keepAffected o t W) U *
      bypass id univ (jointAlarm o t ρ W) U =
      (if flat t U then 1 else 0) * (pass (outerTests M t) univ).w (W * Vacuum.predict o M U) := by
  rw [split_noise o W ρ (outer_facial M t),jointAlarm,bypass_pair t b,mul_left_comm]
  have v (S : Finset (Site M)) (u : Site M → Probe) :
      bypass id (S.image (seat o)) (spread (seat o) u) U = bypass (seat o) S u U := by
    rw [bypass,prod_image (seat_inj _ _).injOn]
    exact prod_congr rfl fun _ _ => by rw [spread_at (seat_inj _ _)]; rfl
  rw [unspoiled,v]
  have e := spread_prod (seat_inj o M) (dirtySet univ W ρ)
    (fun i => skipProbe (observed o W (outer_facial M t) i)) U
  rw [← e]
  rfl

end YMCS.Marked.Shell.LocalPhase
end
