import CircuitTrack

/-!
# A common exponential expansion on the interior of a macroscopic time window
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

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

lemma select_controls (p : ∀ᶠ i in φ, ∃ v, Controls d (X i) (F i) v) :
    ∃ D : ι → PairIndex d → ℝ, ∀ᶠ i in φ, Controls d (X i) (F i) (D i) := by
  refine ⟨fun i => if e : ∃ v, Controls d (X i) (F i) v then e.choose else 0,?_⟩
  filter_upwards [p] with i e
  rw [dif_pos e]
  exact e.choose_spec

theorem Track.sample (a : Track V X R J A)
    (p : ∀ᶠ i in (V:Filter ι), ∃ v, Controls d (X i) (F i) v)
    (y : ∀ᶠ i in (V:Filter ι), F i 0 0 ≤ B) (N : ℕ) :
    ∃ b : PairIndex d → ℝ, ∀ j, j < N →
      Tendsto (fun i => F i (extra N (J i) j) (offset (R i) (J i) j)) (↑V)
        (𝓝 (∑ k, b k * quotient A k ^ j)) := by
  obtain ⟨D,e⟩ := select_controls p
  obtain ⟨w,_,z⟩ := extract V (fun i => enclosed (D i) (X i) N (R i) (J i)) (B:=B)
    (by
      filter_upwards [e,y,a.unit] with i h v t
      exact enclosed_range (fun k => ⟨(h.1 k).1,(h.1 k).2.trans v⟩) t _ _ _)
  refine ⟨fun k => w k * A k.1 ^ N,fun j u => ?_⟩
  have g := a.error e y (fun i => extra N (J i) j) j
  have r : Tendsto (fun i => part (D i) (X i)
      (extra N (J i) j + offset (R i) (J i) j) (offset (R i) (J i) j)) (↑V)
      (𝓝 (∑ k, w k * A k.1 ^ N * quotient A k ^ j)) := by
    simp_rw [factored _ _ _ _ _ j u.le]
    refine tendsto_finsetSum _ fun k _ => ?_
    rw [quotient,← ratio_factor _ _ _ u]
    exact ((z k).mul ((a.powers k.1).pow _)).mul ((a.powers k.2).pow _)
  simpa only [sub_add_cancel,zero_add] using g.add r

#print axioms select_controls
#print axioms Track.sample

end YMCS.Marked.Corner.Circuit
