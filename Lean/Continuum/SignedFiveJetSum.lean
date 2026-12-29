import SignedFiveDerivativeBound
/-! Linear operations on bounds for inverse-coupling derivatives. -/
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
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

lemma BJet.add (a : BJet s D h K f) (b : BJet s D h B g) :
    BJet s D h (K+B) (fun x => f x + g x) := by
  induction h generalizing K B f g with
  | zero => exact fun x e => (norm_add_le _ _).trans (add_le_add (a _ e) (b _ e))
  | succ h ih =>
    obtain ⟨p,u,d,l⟩ := a
    obtain ⟨z,v,e,m₀⟩ := b
    refine ⟨fun x t => (norm_add_le _ _).trans (add_le_add (p _ t) (z _ t)),
      fun x => u x+v x,fun x t => (d x t).add (e x t),?_⟩
    rw [add_mul]
    exact ih l m₀

lemma BJet.neg (a : BJet s D h K f) : BJet s D h K (fun x => -f x) := by
  induction h generalizing K f with
  | zero => exact fun x e => (norm_neg _).le.trans (a x e)
  | succ h ih =>
    obtain ⟨p,u,d,l⟩ := a
    exact ⟨fun x e => (norm_neg _).le.trans (p _ e),fun x => -u x,fun x t => (d x t).neg,ih l⟩

lemma BJet.sub (a : BJet s D h K f) (b : BJet s D h B g) :
    BJet s D h (K+B) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma jet_sum {ι : Type} (a : 0 ≤ D) (S : Finset ι) (f : ι → ℝ → ℂ)
    (b : ∀ i, BJet s D h K (f i)) :
    BJet s D h (S.card*K) (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using BJet.constant s a h 0
  | @insert i S e ih =>
    simp only [sum_insert e,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (b i).add ih

end YMCS.Marked.Shell.LocalPhase
end
