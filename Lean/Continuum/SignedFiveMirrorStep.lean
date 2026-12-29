import SignedFiveMirrorSites
import SignedFiveMirrorGap
/-! The comparison propagates intact to the next layer. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

theorem Mirror.step (b : Mirror q (distanceIn o r) (portion o*t) w n (j+1) F₀ G₀)
    (f : Integrable F₀ (prior _)) (g : Integrable G₀ (prior _)) (a : q.a ≤ 1)
    (u : 1 ≤ r) (c₀ : 0 ≤ t) (p : t ≤ MarkFlow.radius B) (v : 0 ≤ s)
    (e : walkFee q r w * noiseCost M s (portion o*t) ≤ 1)
    (y : Real.exp 1 * q.a^(j+1+1) ≤ q.a^(j+1)) :
    Mirror q r t w n j ((Cut.whole o M).applyK s F₀) ((coreCut o M B).applyK s G₀) := by
  intro D A m₀ l E Y h
  rw [inspect_mark]
  refine (average_pair _ v _ _ f g (charge_pos _ _ _).le
    (show 0 ≤ surcharge q w E.card * q.a^(j+1+1) from
      mul_nonneg (charge_pos _ _ _).le (pow_pos q.pos _).le) e ?_).trans ?_
  · intro W
    have z := (b.pull m₀ l W).bill a u c₀ p h v W
    rw [inspect_mark,inspect_eq G₀ (lock_pair _ _ _ _)] at z
    exact z
  rw [mul_assoc,mul_comm _ (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left y (charge_pos _ _ _).le

end YMCS.Marked.Shell.LocalPhase
end
