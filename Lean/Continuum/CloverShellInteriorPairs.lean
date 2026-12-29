import CloverShellInteriorTransfer
/-! Equality of the marked estimates under chart replacement on both moving rectangles, and inside and outside the centered word. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice
open Torus.Bridge.Chart
variable {H H₁ : Reading}
def Matching (l : ℕ+) (θ t : ℝ) (H H₁ : Reading) :=
  ∀ L ∈ sizes, ∀ᶠ q in aligned l θ L, Matches H H₁ q t


lemma Matches.mean (z : Matches H H₁ q t) (P : Label) (x : Site q.sides) :
    meanOn H q P x = meanOn H₁ q P x := z _ _ (invariant_clover _ _ _) (fun _ _ => rfl)

lemma Matches.word (z : Matches H H₁ q t) (P : Fin n → Label) (y : Fin n → Site q.sides) :
    H q (blockWord H q P y) = H₁ q (blockWord H₁ q P y) := by
  refine z _ _ (invariant_centered _ _ _ _) ?_
  intro U _
  simp only [blockWord,centeredOn,z.mean]

theorem Matching.first (u : Matching l θ t H H₁) : BoxFirst l θ H ↔ BoxFirst l θ H₁ := by
  have z {L : Period} (w : L ∈ sizes)
      (S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
      (b : rect_size S A E = L) (f : rect_size U V W = fun _ => 1)
      (x : MultipleCounts S A E (radixStep l.val θ))
      (y : MultipleCounts U V W (radixStep l.val θ)) :
      boxValue S A E U V W H =ᶠ[approach thermalNode L] boxValue S A E U V W H₁ := by
    filter_upwards [(aligned_rectangle S A E x).eventually (u _ (by rwa [b])),
      (aligned_rectangle U V W y).eventually (u _ (by rw [f];exact fun _ => one_pos))]
      with q a e
    rw [boxValue,boxValue,a.mean,e.mean]
  constructor <;> intro h L w <;> obtain ⟨v,r⟩ := h L w <;> refine ⟨v,?_⟩ <;>
    intro S A E U V W b f x y
  · exact (r S A E U V W b f x y).congr' (z w S A E U V W b f x y)
  exact (r S A E U V W b f x y).congr' (z w S A E U V W b f x y).symm

end MarkFlow

end YMCS.Marked.Shell
end
