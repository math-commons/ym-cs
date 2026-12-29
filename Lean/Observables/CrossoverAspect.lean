import CrossoverLaw

/-!
# Bounded aspect boxes need only a common diverging physical scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

structure Scale (φ : Filter α) (G : α → Mesh 1) (L : α → ℕ) : Prop where
  spacing : Tendsto (fun i => (G i).a) φ (𝓝 0)
  diverge : Tendsto (fun i => (G i).a * L i) φ atTop
  comparable : ∃ K : ℕ, ∀ᶠ i in φ, ∀ j, number (G i) j ∈ Set.Icc (2*L i) (K*L i)

def count (G : α → Mesh 1) (j : Axis) (i : α) := number (G i) j

lemma Scale.live (b : Scale φ G L) : ∀ᶠ i in φ, 0 < L i := by
  filter_upwards [b.diverge.eventually (eventually_gt_atTop 0)] with i h
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at h

lemma Scale.refine {ψ : Filter α} (a : Scale φ G L) (e : ψ ≤ φ) : Scale ψ G L :=
  ⟨a.spacing.mono_left e,a.diverge.mono_left e,⟨_,a.comparable.choose_spec.filter_mono e⟩⟩

lemma Scale.fits (a : Scale φ G L) (e : ∀ᶠ i in φ, L i ≤ U i) (j : Axis) :
    Fits φ L U (count G j) := by
  obtain ⟨K,t⟩ := a.comparable
  refine ⟨K,?_⟩
  filter_upwards [e,t] with i u v
  exact ⟨(v j).1,(v j).2.trans (Nat.mul_le_mul_left K u)⟩

lemma Scale.window (a : Scale φ G L) (p : Clover.Domain l d σ) :
    ∃ U, Clover.Window φ G L U (stretch d σ) ∧ ∀ᶠ i in φ, L i ≤ U i := by
  obtain ⟨K,t⟩ := a.comparable
  have e : 0 < K+1 := by omega
  refine ⟨fun i => (K+1)*L i,Clover.comparable (K:=(↑(K+1:ℕ):ℝ)) p
    a.spacing a.diverge ?_ ?_,.of_forall fun i => Nat.le_mul_of_pos_left _ e⟩
  · filter_upwards [t] with i h j
    exact ⟨(Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (h j).1,
      (h j).2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  filter_upwards [a.live] with i w
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast w.ne' : (L i:ℝ) ≠ 0)]

#print axioms Scale.live
#print axioms Scale.refine
#print axioms Scale.fits
#print axioms Scale.window

end YMCS.Five.Exterior.Counts.Crossover
