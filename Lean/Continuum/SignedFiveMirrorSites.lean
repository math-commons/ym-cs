import SignedFiveMirror
/-! Pull back any collection of terminal local measurements without enlarging their count. -/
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

lemma stationed_local (a : ∀ i, Sensitive i r (A i)) (o : ℕ+) (W : Field M)
    (x : Site (Cells.fine o M)) : Sensitive x (distanceIn o r) (stationed o W A x) := by
  by_cases e : ∃ i, Cells.start o i = x
  · obtain ⟨i,rfl⟩ := e
    rw [stationed_at]
    exact (a i).pull o W
  rw [stationed,Function.extend_apply' _ _ _ e]
  exact sensitive_sure _ _

lemma station_subset (o : ℕ+) (W : Field M) (A : Site M → Comparison.Test M)
    (D : Finset (Site M)) (U : Field (Cells.fine o M)) :
    (hit (stationed o W A) (D.image (Cells.start o))).w U =
      (lock (Cut.whole o M) (hit A D) W).w U := by
  simp only [hit,prod_image (begin_inj o M).injOn,stationed_at,liftTest,lock,pairTest,
    cutRow,Cut.whole,one_mul]

lemma lock_pair (P : Cut o M) (W : Field M) (g g₀ : Comparison.Test M)
    (U : Field (Cells.fine o M)) :
    (pairTest (lock P g W) (lock (Cut.whole o M) g₀ W)).w U =
      (lock P (pairTest g g₀) W).w U := by
  simp only [pairTest,lock,cutRow,Cut.whole,one_mul,mul_assoc]

lemma Mirror.pull (b : Mirror q (distanceIn o r) t w n j F₀ G₀)
    (a : D.card ≤ n) (l : ∀ i, Sensitive i r (A i)) (W : Field M) :
    Shield q (distanceIn o r) t w j
      (markedBy G₀ (lock (Cut.whole o M) (hit A D) W))
      (inspect F₀ (lock (Cut.whole o M) (hit A D) W)) := by
  have h := b (D.image (Cells.start o)) _ (card_image_le.trans a) (stationed_local l o W)
  have e : markedBy G₀ (hit (stationed o W A) (D.image (Cells.start o))) =
      markedBy G₀ (lock (Cut.whole o M) (hit A D) W) := by
    funext U
    simp only [markedBy,station_subset]
  rw [e,inspect_eq F₀ (station_subset o W A D)] at h
  exact h

end YMCS.Marked.Shell.LocalPhase
end
