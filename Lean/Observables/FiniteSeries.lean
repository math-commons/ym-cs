import FinitePowers

/-!
# Polynomial interpolation using the first moments, including the constant moment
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

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

def monoSum (S : Finset ℝ) (c : ℝ → ℝ) (j : ℕ) := ∑ x ∈ S, c x*x^j

lemma monoSum_erase (h : z ∈ S) (c : ℝ → ℝ) (j : ℕ) :
    monoSum (S.erase z) (fun y => (y-z)*c y) j =
      monoSum S c (j+1) - z * monoSum S c j := by
  rw [monoSum,sum_erase_eq_sub h,sub_self,zero_mul,zero_mul,sub_zero,monoSum,
    monoSum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_succ]
  ring

lemma monoSum_eq (a : ∀ j : ℕ, j < S.card → monoSum S c j = monoSum S b j) :
    Set.EqOn c b S := by
  induction S using Finset.strongInductionOn generalizing c b with
  | _ S ih =>
    intro x v
    by_cases u : (S.erase x).Nonempty
    · obtain ⟨z,p⟩ := u
      obtain ⟨q,e⟩ := mem_erase.mp p
      have g : Set.EqOn (fun y => (y-z)*c y) (fun y => (y-z)*b y) (S.erase z) := by
        refine ih _ (erase_ssubset e) (fun j t => ?_)
        rw [card_erase_of_mem e] at t
        rw [monoSum_erase e,monoSum_erase e,a j (by omega),a (j+1) (by omega)]
      exact mul_left_cancel₀ (sub_ne_zero.mpr q.symm) (g (mem_erase.mpr ⟨q.symm,v⟩))
    have t : S = {x} := by
      rw [← insert_erase v,not_nonempty_iff_eq_empty.mp u]
      rfl
    have w := a 0 (card_pos.mpr ⟨x,v⟩)
    simpa [monoSum,t] using w

def spectrumSet (A : Fin d → ℝ≥0) := univ.image fun i => (A i:ℝ)

lemma spectrumSet_card (A : Fin d → ℝ≥0) : (spectrumSet A).card ≤ d := by
  exact card_image_le.trans (by simp)

lemma monoSum_curve (a : spectrumSet A ⊆ S) (m : ℕ) :
    monoSum S (fun x => multiplicity A x) m = curve A m := by
  have e (i : Fin d) (v : i ∈ univ) : (A i:ℝ) ∈ S := a (mem_image.mpr ⟨i,v,rfl⟩)
  rw [curve_heat,heat,← Finset.sum_fiberwise_of_maps_to e,monoSum]
  refine sum_congr rfl fun x _ => ?_
  rw [multiplicity,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ y => congrArg (fun t : ℝ => t ^ m) (mem_filter.mp y).2.symm

lemma spectrumSet_mem (A : Fin d → ℝ≥0) (x : ℝ) :
    x ∈ spectrumSet A ↔ 0 < multiplicity A x := by
  rw [spectrumSet,mem_image,multiplicity,card_pos]
  simp [Finset.Nonempty]

theorem spectrumSet_eq (e : curve A = curve B) : spectrumSet A = spectrumSet B := by
  let S := spectrumSet A ∪ spectrumSet B
  have u : spectrumSet A ⊆ S := subset_union_left
  have v : spectrumSet B ⊆ S := subset_union_right
  have w : Set.EqOn (fun x => (multiplicity A x:ℝ)) (fun x => (multiplicity B x:ℝ)) S :=
    monoSum_eq fun j _ => by rw [monoSum_curve u,monoSum_curve v,e]
  ext x
  by_cases p : x ∈ S
  · have t : multiplicity A x = multiplicity B x := Nat.cast_injective (R:=ℝ) (w p)
    rw [spectrumSet_mem,spectrumSet_mem,t]
  exact iff_of_false (fun i => p (u i)) (fun i => p (v i))

#print axioms monoSum_erase
#print axioms monoSum_eq
#print axioms spectrumSet_card
#print axioms monoSum_curve
#print axioms spectrumSet_mem
#print axioms spectrumSet_eq

end YMCS.Five.Exterior.Counts.Crossover
