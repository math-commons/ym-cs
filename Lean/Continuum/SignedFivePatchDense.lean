import SignedFivePatchEcho
/-! The witness width and the slab width are independent. -/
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

variable {R E : Finset ι}

structure PatchSignal (w b : ℕ) (t : ℝ) (f : Probe) : Prop where
  local_time : block (w-1) 2 f
  fire : ∀ (N : Shape) (U : Field N), f.f (input U) ≠ 0 → U ∈ alarm N b t

lemma Placed.patch_dense (g : Placed q A x) (h₀ : S ⊆ A) (z : 0 < n) (a : ∀ j ∈ S, PatchSignal n m t (u j))
    (b : ∀ j ∈ S, instant x j+n ≤ r+1) (e : r+1 ≤ w*S.card) (i : ℕ) :
    PatchDense (echoShape q r i) r w m (line A x u) t := by
  have g := g.less h₀
  let p := (Finset.equivFin S).symm
  refine ⟨S.card,fun j => x (p j),e,⟨?_,?_,?_⟩⟩
  · intro j l h
    apply p.injective
    exact Subtype.ext (g.inj (p j).property (p l).property h)
  · intro j
    have y := b _ (p j).property
    unfold instant at y
    refine ⟨by omega,fun d v => ?_⟩
    rw [transverse _ _ _ _ v]
    exact g.fits _ (p j).property d v
  intro U h j
  apply (a _ (p j).property).fire
  intro v
  apply h
  apply prod_eq_zero (h₀ (p j).property)
  change (u (p j)).f (Unpaired.travel (x (p j)) (input U)) = 0
  rw [travel_field]
  exact v


end YMCS.Marked.Shell.LocalPhase
end
