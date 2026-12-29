import SignedFiveJoinSite
/-! The union of the two lists costs at most one slot per distinct site. -/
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

lemma joint_prod (S E : Finset (Site N)) (u v : Site N → Probe) (U : Field N) :
    siteProd (S ∪ E) (jointSite S E u v) U = siteProd S u U * siteProd E v U := by
  have b : (S ∪ E).filter (fun x => x ∈ S) = S := by ext x; simp
  have d : (S ∪ E).filter (fun x => x ∈ E) = E := by ext x; simp
  simp only [siteProd,jointSite,prod_mul_distrib]
  rw [← prod_filter,← prod_filter,b,d]

lemma union_quantity (b : E.card ≤ m) (z : S.Nonempty) :
    ((S ∪ E) \ S).card ≤ m ∧ (S ∪ E).card ≤ (m+1)*S.card := by
  constructor
  · exact (card_le_card (show (S ∪ E) \ S ⊆ E from fun i h =>
      (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2)).trans b
  rw [add_mul,one_mul]
  have u := card_union_le S E
  have y := Nat.le_mul_of_pos_right m (card_pos.mpr z)
  omega

def Augmented (q : Mesh 1) (k : ℤ) (w j d m : ℕ) (l c : ℝ) :=
  ∀ (u v : Site q.sides → Probe) (t : ℝ), c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
    (∀ i, Signal w t (u i)) → ∀ E : Finset (Site q.sides), E.card ≤ m →
    (∀ i ∈ E, block (w-1) 2 (v i)) → ∀ S : Finset (Site q.sides),
    S.Nonempty → S.card ≤ d →
    ‖Torus.expectation (beta 1 q.a) k
      (fun U => ((siteProd S u U * siteProd E v U:ℝ):ℂ))‖ ≤ (q.a^j)^S.card

end YMCS.Marked.Shell.LocalPhase
end
