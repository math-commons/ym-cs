import SignedFiveSpreadRead
/-! Deterministic bounds which can be transported across an equality of lattice shapes. -/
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

def response (q : Mesh 1) (k : ℤ) (X : Site M → Site N)
    (D H : Finset (Site M)) (u v : Site M → Probe)
    (E : Finset (Site N)) (f : Site N → Probe) :=
  Torus.expectation (beta 1 q.a) k (fun U =>
    inserted E f U * ((gathered X D v U * bypass X H u U:ℝ):ℂ))

def Responds (N : Shape) (q : Mesh 1) (k : ℤ) (w m j : ℕ) (l c : ℝ) :=
  ∀ (M : Shape) (X : Site M → Site N), Function.Injective X →
    ∀ (u v : Site M → Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ i, PatchSignal w m t (u i)) → (∀ i, block (w-1) 2 (v i)) →
      ∀ (E : Finset (Site N)) (f : Site N → Probe), (∀ i ∈ E, block (w-1) 2 (f i)) →
      ∀ (D H : Finset (Site M)),
        ‖Torus.expectation (beta 1 q.a) k (inserted E f) -
          response q k X ∅ H u v E f‖ ≤ surcharge q w E.card * q.a^(j+1) ∧
        ‖Torus.expectation (beta 1 q.a) k (inserted E f) -
          response q k X D H u v E f‖ ≤ 4*surcharge q w (E.card + D.card)

lemma PatchLaw.response_estimates (p : PatchLaw q k w m j l c) (a : q.a ≤ 1) :
    Responds q.sides q k w m j l c := by
  intro M X h u v t b z g E f e D H
  have r (A B : Finset (Site M)) := p (spread X u) (jointSite E (A.image X) f (spread X v))
    t b (spread_signal h z) (E ∪ A.image X)
    (fun i _ => both_local e (spread_local h g) i) (B.image X)
  have d₀ := (r ∅ H).1
  have f₀ := spread_read q k h ∅ ∅ u v E f
  rw [spread_read _ _ h] at d₀
  simp only [image_empty,union_empty] at d₀ f₀
  rw [f₀,combined_empty] at d₀
  refine ⟨d₀,?_⟩
  have l₀ (A B : Finset (Site M)) :
      ‖combinedAt q k X A B u v E f‖ ≤ 2*surcharge q w (E.card + A.card) := by
    rw [← spread_read _ _ h]
    apply (r A B).2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact charge_mono a ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have o := l₀ ∅ ∅
  rw [combined_empty,card_empty,add_zero] at o
  have o₀ := o.trans (mul_le_mul_of_nonneg_left
    (charge_mono a (Nat.le_add_right _ D.card)) (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add o₀ (l₀ D H)).trans_eq (by ring))

end YMCS.Marked.Shell.LocalPhase
end
