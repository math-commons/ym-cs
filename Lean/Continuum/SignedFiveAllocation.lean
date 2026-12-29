import SignedFivePlaces
/-! A reusable criterion for assembling the transfer product. -/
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

def Payable (q : Mesh 1) (k : ℤ) (j w : ℕ) (S : Finset ι) (u : ι → Probe) :=
  ∀ (A : Finset ι), A ⊆ S → ∀ (x : ι → Index), Placed q A x → ∀ b : ℕ,
    0 < b → b = w*A.card → (∀ i ∈ A, instant x i+w ≤ b) →
      Stitched k q j (b-1) (line A x u) (w*A.card) 0

def Built (q : Mesh 1) (k : ℤ) (j w d : ℕ) (S : Finset ι) (x : ι → Index) (u : ι → Probe) :=
  ∃ g, Stitched k q j (d-1) (line S x u) (w*S.card) g

lemma Payable.mono (p : Payable q k j w S u) (a : A ⊆ S) : Payable q k j w A u :=
  fun B v => p B (v.trans a)

lemma Payable.prefix (p : Payable q k j w S u) (g : Placed q S x) (a : 0 < b)
    (v : ∀ i ∈ S, instant x i+w ≤ b) (e : S = ∅ ∨ b = w*S.card) :
    Built q k j w b S x u := by
  rcases e with l|l
  · subst S
    refine ⟨b-1+1,?_⟩
    rw [line_zero,card_empty,mul_zero]
    exact .clear _
  exact ⟨0,p S Subset.rfl x g b a l v⟩

lemma append_built (a : 0 < b) (h : b < d)
    (p : Built q k j w b (early S (instant x) b) x u)
    (v : Built q k j w (d-b) (late S (instant x) b) (rewind x b) u) :
    Built q k j w d S x u := by
  obtain ⟨r,e⟩ := p
  obtain ⟨s,z⟩ := v
  refine ⟨r+s,?_⟩
  have l := Stitched.glue e z
  rw [split_pay,← concatenate _ _ _ a,show b-1+1+(d-b-1) = d-1 by omega] at l
  exact l

end YMCS.Marked.Shell.LocalPhase
end
