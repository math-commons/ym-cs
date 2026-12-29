import CircuitForm

/-!
# Cauchy bounds for a combination of rows of an enlarged Gram table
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

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

open Five.Exterior.Slab.AlongTime
variable {a₀ b₀ r₀ n₀ s₀ t₀ : ι → ℕ} {β₀ : ι → ℝ} {L₀ : ι → Fin m → Input → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma gram_square (v : Fin m → E) (c : Fin m → ℂ) :
    ‖∑ i, c i • v i‖^2 = quad (fun i j => ⟪v j,v i⟫_ℂ) c := by
  rw [← self_real,quad]
  simp only [inner_sum,sum_inner,inner_smul_right,inner_smul_left,mul_sum]
  apply congrArg Complex.re
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma combination (v : Fin m → E) (w : E) (c : Fin m → ℂ) :
    ‖∑ i, c i * ⟪w,v i⟫_ℂ‖^2 ≤
      quad (fun i j => ⟪v j,v i⟫_ℂ) c * (⟪w,w⟫_ℂ).re := by
  rw [← gram_square,self_real,← mul_pow,mul_comm _ ‖w‖]
  have y := norm_inner_le_norm (𝕜:=ℂ) w (∑ i, c i • v i)
  rw [inner_sum] at y
  simp only [inner_smul_right] at y
  exact pow_le_pow_left₀ (norm_nonneg _) y _

lemma gram_bound (v : Fin m → E) (c : Fin m → ℂ)
    (h : ∀ i, (⟪v i,v i⟫_ℂ).re ≤ B) :
    quad (fun i j => ⟪v j,v i⟫_ℂ) c ≤ (∑ i, ‖c i‖ * Real.sqrt B)^2 := by
  rw [← gram_square]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by rw [← self_real];exact h i))
    (norm_nonneg _)

lemma unit_gram_bound (v : Fin m → E) (c : Fin m → ℂ)
    (h : ∀ i, (⟪v i,v i⟫_ℂ).re ≤ B) (y : ‖c‖ = 1) :
    quad (fun i j => ⟪v j,v i⟫_ℂ) c ≤ ((m:ℝ) * Real.sqrt B)^2 := by
  refine (gram_bound v c h).trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ 2)
  have p := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm c i).trans_eq y) (Real.sqrt_nonneg B))
  simpa using p

#print axioms gram_square
#print axioms combination
#print axioms gram_bound
#print axioms unit_gram_bound

end YMCS.Marked.Corner.Circuit
