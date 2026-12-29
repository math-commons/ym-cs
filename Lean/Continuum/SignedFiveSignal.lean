import SignedFivePlaces
/-! A real probe at each specified site may use the full transverse plane. -/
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

structure Signal (w : ℕ) (t : ℝ) (f : Probe) : Prop where
  local_time : block (w-1) 2 f
  fire : ∀ (N : Shape) (U : Field N), f.f (input U) ≠ 0 → U ∈ alarm N 1 t

lemma transverse (q : Mesh 1) (r i : ℕ) (z : Axis) (a : z ≠ 2) :
    (echoShape q r i z).val = (q.sides z).val := by
  have m (d : Axis) : max 1 (q.sides d).val = (q.sides d).val := max_eq_right (q.sides d).pos
  fin_cases z
  · exact m 0
  · exact m 1
  · exact (a rfl).elim

lemma Placed.dense (g : Placed q S x) (z : 0 < w) (a : ∀ j ∈ S, Signal w t (u j))
    (b : ∀ j ∈ S, instant x j+w ≤ r+1) (e : r+1 ≤ w*S.card) (i : ℕ) :
    DenseIn (echoShape q r i) r w (line S x u) t := by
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
  apply prod_eq_zero (p j).property
  change (u (p j)).f (Unpaired.travel (x (p j)) (input U)) = 0
  rw [travel_field]
  exact v

end YMCS.Marked.Shell.LocalPhase
end
