import SignedFiveCopySites
/-! A fixed witness set for the repeated probe, independent of the field being integrated. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

variable {P : Mesh 1 → Prop} {K : ℝ}

variable {α : Type} [Fintype α] {w : ℕ} {u : α → Index}

structure Witness (N : Shape) (r : ℕ) (f : Probe) (t : ℝ) (u : α → Index) : Prop where
  inj : Function.Injective u
  inside : ∀ a, Internal N r (u a)
  fire : ∀ U : Field N, f.f (input U) ≠ 0 →
    ∀ a, slide (locate N (u a)) U ∈ alarm N 1 t

lemma Witness.copies (b : Witness N r f t u) (q : span r i ≤ (N 2).val) :
    ∃ S : Finset (Site N), S.card = Fintype.card α * i ∧ forcesAt S (expand r 2 i f) t := by
  let z (p : α × Fin i) := twin N r (u p.1) p.2
  have h : Function.Injective z := by
    intro a c e
    have y := twin_unique (b.inside a.1) (b.inside c.1) a.2 c.2 q e
    exact Prod.ext (b.inj y.1) y.2
  refine ⟨univ.image z,by rw [card_image_of_injective _ h,card_univ,Fintype.card_prod,Fintype.card_fin],?_⟩
  intro U e x v
  obtain ⟨⟨a,j⟩,_,rfl⟩ := mem_image.mp v
  have w := b.fire _ (open_copy U e j.isLt) a
  rw [slide_twice] at w
  exact w

end YMCS.Marked.Shell.LocalPhase
end
