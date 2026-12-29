import PeriodicRecover

/-!
# Track every moving reading by an actual probability vector even when it drifts
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

def Reads (φ : Filter α) (A : α → StateWord → ℂ) (R : Fin m → StateWord)
    (U : α → Partial i) := ∀ j, Agrees φ A (fun k => U k j) (R j.val)

lemma Reads.basic (φ : Filter α) (A : α → StateWord → ℂ)
    (i : Fin m) (R : Fin m → StateWord) :
    Reads φ A R (fun k => few i R (A k)) := by
  intro j
  simp only [Agrees,few,sub_self]
  exact tendsto_const_nhds

lemma Reads.refine {δ : Filter α} (b : Reads φ A R U) (e : δ ≤ φ) :
    Reads δ A R U := fun j => (b j).refine e

lemma Reads.tends (b : Reads φ A R U) (k : Choice.Converges φ A χ) :
    Tendsto U φ (𝓝 (few i R χ)) :=
  tendsto_pi_nhds.mpr fun j => (b j).read k

lemma Estimator.tracks (K : Estimator S i R) (b : Reads φ A R U) (a : Probability q)
    (k : Choice.Converges φ A (mixture S q)) :
    Tendsto (fun j => K.predict (U j)) φ (𝓝 q) := by
  have y := (K.cont.tendsto _).comp (b.tends k)
  rwa [K.exact q a] at y

lemma mixture_tends {Z : α → Fin n → ℝ} (b : Tendsto Z φ (𝓝 q)) (S : Sectors F ψ R₀ n)
    (x : StateWord) : Tendsto (fun j => mixture S (Z j) x) φ (𝓝 (mixture S q x)) := by
  unfold Choice.mixture
  exact tendsto_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp b k)).mul_const _

theorem Estimator.predicts (K : Estimator S i R) (a : Admits φ A S)
    (b : Reads φ A R U) (w : Agrees φ A f x) :
    Tendsto (fun j => f j - mixture S (K.predict (U j)) x) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨q,y,k⟩ := a V v
  have r := ((w.refine v).read k).sub (mixture_tends (K.tracks (b.refine v) y k) S x)
  rwa [sub_self] at r

theorem Estimator.words (K : Estimator S i R) (a : Admits φ A S) (b : Reads φ A R U)
    (x : StateWord) :
    Tendsto (fun j => A j x - mixture S (K.predict (U j)) x) φ (𝓝 0) :=
  K.predicts a b (by simp only [Agrees,sub_self];exact tendsto_const_nhds)

#print axioms Reads.basic
#print axioms Reads.refine
#print axioms Reads.tends
#print axioms Estimator.tracks
#print axioms mixture_tends
#print axioms Estimator.predicts
#print axioms Estimator.words

end YMCS.Marked.InfiniteBox.Periodic
