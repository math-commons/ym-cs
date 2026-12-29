import CircuitWindow

/-!
# Equally spaced samples suppress all but finitely many pairs of transfer modes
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

structure Track (V : Ultrafilter ι) (X : ι → ℕ → ℝ) (R J : ι → ℕ)
    (A : Fin d → ℝ) : Prop where
  unit : ∀ᶠ i in (V:Filter ι), ∀ j, X i j ∈ Set.Icc (0:ℝ) 1
  tail : Tendsto (fun i => X i d ^ R i) (↑V) (𝓝 0)
  powers : ∀ j : Fin d, Tendsto (fun i => X i j ^ J i) (↑V) (𝓝 (A j))

theorem track_exists (d : ℕ) (J : ι → ℕ)
    (p : ∀ᶠ i in (V:Filter ι), ∀ j, X i j ∈ Set.Icc (0:ℝ) 1)
    (y : Tendsto (fun i => X i d ^ R i) (↑V) (𝓝 0)) :
    ∃ A : Fin d → ℝ, Track V X R J A := by
  obtain ⟨A,_,t⟩ := extract V (fun i (j : Fin d) => X i j ^ J i) (B:=1)
    (p.mono fun _ e j => ⟨pow_nonneg (e _).1 _,pow_le_one₀ (e _).1 (e _).2⟩)
  exact ⟨A,p,y,t⟩

lemma Track.nn (a : Track V X R J A) (k : PairIndex d) : 0 ≤ quotient A k := by
  have w (j : Fin d) : 0 ≤ A j := ge_of_tendsto (a.powers j)
    (a.unit.mono fun _ e => pow_nonneg (e _).1 _)
  exact div_nonneg (w _) (w _)

lemma Track.error (a : Track V X R J A) {D : ι → PairIndex d → ℝ}
    (p : ∀ᶠ i in (V:Filter ι), Controls d (X i) (F i) (D i))
    (y : ∀ᶠ i in (V:Filter ι), F i 0 0 ≤ B) (T : ι → ℕ) (j : ℕ) :
    Tendsto (fun i => F i (T i) (offset (R i) (J i) j) -
      part (D i) (X i) (T i + offset (R i) (J i) j) (offset (R i) (J i) j)) (↑V) (𝓝 0) := by
  have z := a.tail.const_mul B
  rw [mul_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (p.mono fun _ u => (u.2 _ _).1) ?_
  filter_upwards [a.unit,p,y] with i e b t
  refine (b.2 _ _).2.trans (mul_le_mul t ?_ (pow_nonneg (e _).1 _) ?_)
  · rw [offset,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (e _).1 _) (pow_le_one₀ (e _).1 (e _).2)
  have h := (b.2 0 0).1
  have k : 0 ≤ part (D i) (X i) (0+0) 0 := by
    simp only [part,Nat.add_zero,pow_zero,mul_one]
    exact sum_nonneg fun j _ => (b.1 j).1
  exact le_trans (le_trans k (sub_nonneg.mp h)) t

#print axioms track_exists
#print axioms Track.nn
#print axioms Track.error

end YMCS.Marked.Corner.Circuit
