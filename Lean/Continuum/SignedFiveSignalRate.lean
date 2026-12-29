import SignedFiveSignal
import SignedFiveAssemble
/-! The density needed in each paid interval follows from its length and site count. -/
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
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

lemma signals_pay (p : Fund k q) (e : Echoes k l c w (j+1) q) (y : 0 < w)
    (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ i ∈ S, Signal w t (u i)) (m : 4*(w*S.card) ≤ lengthT q) :
    Payable q k j w S u := by
  intro A a x o b z h d
  have q₀ : ∀ i ∈ A, Signal w t (u i) := fun j y => g j (a y)
  have v₀ := Nat.mul_le_mul_left w (card_le_card a)
  have b₀ : b-1+1 = w*A.card := (Nat.sub_add_cancel z).trans h
  have s := fits_line y d (fun i l => (q₀ i l).local_time)
  have w₀ := o.dense (r:=b-1) y q₀ (by rw [Nat.sub_add_cancel z]; exact d) b₀.le (times q (b-1))
  have u₀ := pay_dense p e s (by omega) v w₀
  rwa [b₀] at u₀

theorem signal_rate (p : Fund k q) (e : Echoes k l c w (j+1+1) q) (y : 0 < w)
    (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ i ∈ S, Signal w t (u i)) (m : 4*(w*S.card) ≤ lengthT q)
    (a : S.Nonempty) (b : Placed q S x) (d : FitsRow S (instant x) w (lengthT q-1)) :
    readout (beta 1 q.a) k q.sides (line S x u) ≤ (q.a^j)^S.card :=
  line_rate y (signals_pay p e y v g m) p (card_pos.mpr a) (by omega) b d

end YMCS.Marked.Shell.LocalPhase
end
