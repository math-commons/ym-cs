import SignedFivePatchCount
/-! Reflection need only preserve the existence of a failure somewhere in each translated patch. -/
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

variable {η K : ℝ}

variable {α : Type} [Fintype α] {u₀ : α → Index}

def patchForces (S : Finset (Site N)) (f : Probe) (b : ℕ) (t : ℝ) :=
  ∀ U : Field N, f.f (input U) ≠ 0 → ∀ z ∈ S, slide z U ∈ alarm N b t

structure PatchWitness (N : Shape) (r b : ℕ) (f : Probe) (t : ℝ) (u₀ : α → Index) : Prop where
  inj : Function.Injective u₀
  inside : ∀ a, Internal N r (u₀ a)
  fire : ∀ U : Field N, f.f (input U) ≠ 0 →
    ∀ a, slide (locate N (u₀ a)) U ∈ alarm N b t

lemma PatchWitness.copies (b : PatchWitness N r w f t u₀) (q : span r i ≤ (N 2).val) :
    ∃ S : Finset (Site N), S.card = Fintype.card α * i ∧ patchForces S (expand r 2 i f) w t := by
  let z (p : α × Fin i) := twin N r (u₀ p.1) p.2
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

def PatchDense (N : Shape) (r w b : ℕ) (f : Probe) (t : ℝ) :=
  ∃ n : ℕ, ∃ u : Fin n → Index, r+1 ≤ w*n ∧ PatchWitness N r b f t u


end YMCS.Marked.Shell.LocalPhase
end
