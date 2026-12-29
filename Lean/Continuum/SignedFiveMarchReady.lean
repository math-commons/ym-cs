import SignedFiveMarch
/-! Simultaneous bounds for the whole family of translated initial insertions. -/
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

def Equipped (q : Mesh 1) (k : ℤ) (C : Channel q.sides M) (r : ℕ) (c : ℝ) (w n j : ℕ) :=
  ∀ (S : Finset (Site q.sides)) (f : Site q.sides → Probe), S.card ≤ n →
    (∀ i ∈ S, block 7 2 (f i)) →
    Shield q r (fractionCut q c) w j (C.send (initDensity q k (inserted S f)))
      (Torus.expectation (beta 1 q.a) k (inserted S f))

lemma fraction_mul (q : Mesh 1) (o : ℕ+) (c : ℝ) :
    fractionCut q (portion o*c) = portion o * fractionCut q c := by
  rw [fractionCut,fractionCut,mul_assoc]

lemma Equipped.advance {C : Channel q.sides (Cells.fine o M)}
    (h : Equipped q k C (distanceIn o r) (portion o*c) w n (j+1))
    (a : q.a ≤ 1) (u : 1 ≤ r) (c₀ : 0 ≤ fractionCut q c)
    (p : fractionCut q c ≤ MarkFlow.radius B) (v : 0 ≤ s)
    (e : walkFee q r w * noiseCost M s (fractionCut q (portion o*c)) ≤ 1)
    (y : Real.exp 1 * q.a^(j+1+1) ≤ q.a^(j+1)) :
    Equipped q k (.step C (coreCut o M B) v) r c w n j := by
  intro S f m₀ z
  have g := h S f m₀ z
  rw [fraction_mul] at g e
  exact g.step (C.send_int (start_int q k S f)) a u c₀ p v e y

end YMCS.Marked.Shell.LocalPhase
end
