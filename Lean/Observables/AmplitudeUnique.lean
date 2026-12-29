import VolumeMoving

/-!
# A positive finite exponential expansion is determined by integer dilations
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

lemma series_unique (p : ∀ x ∈ S, 0 < x) (a : ∀ x ∈ S, 0 ≤ c x) (v : ∀ x ∈ S, 0 ≤ b x)
    (u : ∀ m : ℕ, 0 < m → series S c m = series S b m) : Set.EqOn c b S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let M := ∑ x ∈ S, (c x+b x)
      have m (x) (i : x ∈ S) : c x + b x ≤ M :=
        single_le_sum (f:=fun t => c t + b t) (fun j e => add_nonneg (a j e) (v j e)) i
      have w : BoundedOn S M c := fun x e =>
        ⟨a x e,(le_add_of_nonneg_right (v x e)).trans (m x e)⟩
      have z : BoundedOn S M b := fun x e =>
        ⟨v x e,(le_add_of_nonneg_left (a x e)).trans (m x e)⟩
      have t : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have e : c (S.max' h) = b (S.max' h) :=
        tendsto_nhds_unique tendsto_const_nhds
          (match_peak (D₀:=fun _ => c) t p h (fun _ => w) z (fun i => u _ (Nat.succ_pos i)))
      have q := S.max'_mem h
      have r := ih _ (erase_ssubset q) (fun _ g => p _ (mem_of_mem_erase g))
        (fun _ g => a _ (mem_of_mem_erase g)) (fun _ g => v _ (mem_of_mem_erase g)) (by
          intro n k
          rw [series,series,sum_erase_eq_sub q,sum_erase_eq_sub q,e]
          exact congrArg (· - b (S.max' h) * S.max' h ^ (n:ℝ)) (u n k))
      intro x g
      by_cases i : x = S.max' h
      · exact i.symm ▸ e
      exact r (mem_erase.mpr ⟨i,g⟩)
    exact fun _ g => (h ⟨_,g⟩).elim

def multiplicity (A : Fin d → ℝ≥0) (x : ℝ) :=
  (univ.filter fun i => (A i:ℝ) = x).card

lemma curve_series (A : Fin d → ℝ≥0) (p : 0 < z) :
    curve A z = series (bases A) (fun x => multiplicity A x) z := by
  let L := univ.image fun i => (A i:ℝ)
  have y : curve A z = series L (fun x => multiplicity A x) z := by
    have h (i : Fin d) (_ : i ∈ univ) : (A i:ℝ) ∈ L := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [curve,series,← Finset.sum_fiberwise_of_maps_to h]
    refine sum_congr rfl fun x _ => ?_
    rw [multiplicity,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ e => congrArg (fun t : ℝ => t ^ z) (mem_filter.mp e).2
  rw [y,series,series]
  by_cases h : (0:ℝ) ∈ L
  · change _ = ∑ x ∈ L.erase 0, (multiplicity A x:ℝ)*x^z
    rw [sum_erase_eq_sub h,zero_rpow p.ne',mul_zero,sub_zero]
  rw [show bases A = L from erase_eq_of_notMem h]

#print axioms series_unique
#print axioms curve_series

end YMCS.Five.Exterior.Counts.Crossover
