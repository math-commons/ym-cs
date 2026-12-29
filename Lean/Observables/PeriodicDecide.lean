import PeriodicPredict

/-!
# Finite convergence tests and identification of the limiting weights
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

theorem Estimator.iff (K : Estimator S i R) (a : Admits φ A S) (b : Reads φ A R U)
    (z : Probability q) :
    Choice.Converges φ A (mixture S q) ↔ Tendsto (fun j => K.predict (U j)) φ (𝓝 q) := by
  refine ⟨K.tracks b z, fun v x => ?_⟩
  have y := (K.words a b x).add (mixture_tends v S x)
  simpa only [sub_add_cancel,zero_add] using y

theorem Estimator.test (K : Estimator S i R) (a : Admits φ A S) (b : Reads φ A R U)
    (z : Probability q) :
    Choice.Converges φ A (mixture S q) ↔ Tendsto U φ (𝓝 (few i R (mixture S q))) := by
  refine ⟨b.tends, fun v => (K.iff a b z).mpr ?_⟩
  have y := (K.cont.tendsto _).comp v
  rwa [K.exact q z] at y

theorem Estimator.unique [φ.NeBot] (K : Estimator S i R) (a : Admits φ A S)
    (b : Reads φ A R U) :
    (∃! q, Probability q ∧ Choice.Converges φ A (mixture S q)) ↔
      ∀ j, ∃ z, Tendsto (fun k => U k j) φ (𝓝 z) := by
  constructor
  · rintro ⟨q,⟨_,c⟩,_⟩ j
    exact ⟨_,(b j).read c⟩
  intro t
  obtain ⟨V,y⟩ := Ultrafilter.exists_le φ
  obtain ⟨q,z,c⟩ := a V y
  have d : Tendsto U φ (𝓝 (few i R (mixture S q))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    obtain ⟨_,v⟩ := t j
    unfold few
    rwa [← tendsto_nhds_unique (v.mono_left y) (((b.refine y) j).read c)]
  have g := (K.test a b z).mpr d
  exact ⟨q,⟨z,g⟩,fun _ q' => tendsto_nhds_unique (K.tracks b q'.1 q'.2) (K.tracks b z g)⟩

theorem Admits.realizes [φ.NeBot] (a : Admits φ A h.S) (b : Choice.Converges φ A χ) :
    ∃! q, h.Realizes q χ := by
  obtain ⟨V,y⟩ := Ultrafilter.exists_le φ
  obtain ⟨q,z,c⟩ := a V y
  have d : χ = mixture h.S q := funext fun x => tendsto_nhds_unique ((b x).mono_left y) (c x)
  subst χ
  exact ⟨q,h.realizes z,fun _ v =>
    Choice.mixture_injective h.scalar h.theory h.rep h.S v.2.1.symm⟩

theorem rational_n (h : Model l r n F ψ R₀) :
    ∃ (Q : Fin n → Mass.Trial) (i : Fin n), Nonempty (Estimator h.S i (Mass.word ∘ Q)) := by
  have a := rational h
  rwa [h.S.count h.scalar h.theory h.rep] at a

#print axioms Estimator.iff
#print axioms Estimator.test
#print axioms Estimator.unique
#print axioms Admits.realizes
#print axioms rational_n

end YMCS.Marked.InfiniteBox.Periodic
