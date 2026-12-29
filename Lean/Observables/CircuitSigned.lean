import CircuitPanels

/-!
# Two-gap spectral control for the signed integral
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

lemma extract {J : Type} (V : Ultrafilter ι) (e : ι → J → ℝ) {B : ℝ}
    (h : ∀ᶠ i in (V:Filter ι), ∀ j, e i j ∈ Set.Icc (0:ℝ) B) :
    ∃ v : J → ℝ, (∀ j, v j ∈ Set.Icc (0:ℝ) B) ∧
      ∀ j, Tendsto (fun i => e i j) (↑V) (𝓝 (v j)) := by
  have w (j : J) : ∃ z, z ∈ Set.Icc (0:ℝ) B ∧
      Tendsto (fun i => e i j) (↑V) (𝓝 z) :=
    isCompact_Icc.ultrafilter_le_nhds (V.map fun i => e i j)
      (le_principal_iff.mpr (h.mono fun _ a => a j))
  choose v x y using w
  exact ⟨v,x,y⟩

lemma closed {X : ι → ℕ → ℝ} {F : ι → ℕ → ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (g : ∀ i, ∃ v, Controls d (X i) (F i) v)
    (x : ∀ j, Tendsto (fun i => X i j) (↑V) (𝓝 (u j)))
    (y : ∀ j k, Tendsto (fun i => F i j k) (↑V) (𝓝 (G j k))) :
    ∃ v, Controls d u G v := by
  choose A h using g
  obtain ⟨v,b,w⟩ := extract V A
    (((y 0 0).eventually_lt_const (lt_add_one (G 0 0))).mono fun i e j =>
      ⟨((h i).1 j).1,((h i).1 j).2.trans e.le⟩)
  refine ⟨v,fun j => ⟨(b j).1,le_of_tendsto_of_tendsto (w j) (y 0 0)
    (.of_forall fun i => ((h i).1 j).2)⟩,?_⟩
  intro t s
  have r : Tendsto (fun i => part (A i) (X i) (t+s) s) (↑V) (𝓝 (part v u (t+s) s)) :=
    tendsto_finsetSum univ fun j _ => (w j).mul (((x j.1).pow _).mul ((x j.2).pow _))
  have z := (y t s).sub r
  exact ⟨ge_of_tendsto z (.of_forall fun i => ((h i).2 t s).1),
    le_of_tendsto_of_tendsto z ((y 0 0).mul ((x d).pow s))
      (.of_forall fun i => ((h i).2 t s).2)⟩

theorem signed_controls (p : 0 ≤ β) (l a b : ℕ)
    (z : ∀ i, Local r 2 (L i)) (w : ∀ i, Continuous (L i))
    (n d : ℕ) (c : Fin m → ℂ) :
    ∃ v, Controls d (unitWeight (bareList l β a b))
      (fun t s => scaled β l a b r (n+t) L s c) v := by
  obtain ⟨Y,W,y⟩ := represent p l a b z w
  apply closed (V:=Ultrafilter.of atTop)
    (X:=fun j => unitWeight (Cutoff.raw (Y j)))
    (F:=fun j t s => sequence Y W r (n+t) s j c)
  · exact fun j => panel Y W r n j d c
  · exact fun i => (y.1 i).mono_left (Ultrafilter.of_le _)
  · exact fun _ _ => (y.limit _ _ _).mono_left (Ultrafilter.of_le _)

#print axioms extract
#print axioms closed
#print axioms signed_controls

end YMCS.Marked.Corner.Circuit
