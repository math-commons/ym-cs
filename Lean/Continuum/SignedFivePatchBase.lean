import SignedFivePatchCombine
/-! Level zero at the terminal order of the same weighted sieve. -/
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

lemma charge_one (q : Mesh 1) (w : ℕ) : surcharge q w 0 = 1 := by simp [surcharge]

lemma charge_large (p : q.a ≤ 1) (w n : ℕ) : 1 ≤ surcharge q w n :=
  (charge_one q w).ge.trans (charge_mono p (Nat.zero_le n))

lemma patch_raw (b : PatchOrders q k w j d m l c)
    (u : Site q.sides → Probe) (v : c*MarkFlow.radius (beta 1 q.a/l) ≤ t)
    (g : ∀ x, PatchSignal w m t (u x)) (A : Finset (Site q.sides)) (p : A.card ≤ d) :
    readout (beta 1 q.a) k q.sides (siteLine A u) ≤ (q.a^j)^A.card := by
  have y := b u u _ v g ∅ (by simp) (by simp) A p
  rw [card_empty,charge_one,one_mul] at y
  rw [← reading_free]
  have e : accompanied q k u u ∅ A ∅ = manyAt q k u A ∅ := by
    have z : (fun U => density (beta 1 q.a) k U * inserted ∅ u U) = density (beta 1 q.a) k := by
      funext U
      simp [inserted,siteProd]
    rw [accompanied,z]
    rfl
  rwa [e] at y

end YMCS.Marked.Shell.LocalPhase
end
