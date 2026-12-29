import CloverShellBuckets
/-! Pointwise domination of arbitrary products of shifted clovers, including repeated sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
variable {P : ℝ}

theorem clover_bins (g : 0 < β) (v : 0 ≤ B) (hn : 1 ≤ n)
    (p : Fin n → Label) (x : Fin n → Site N) (d : Fin n → ℂ) (b : ∀ i, ‖d i‖ ≤ B)
    (U : Field N) :
    ‖∏ i, (Y β U (x i) (p i) - d i)‖ ≤ (2+B)^n * bins β x U := by
  let f (i : Fin n) := ‖Y β U (x i) (p i)‖
  obtain ⟨i,_,u⟩ := exists_max_image univ f ⟨⟨0,hn⟩,mem_univ _⟩
  rw [norm_prod]
  have t : ∀ j, ‖Y β U (x j) (p j) - d j‖ ≤ f i+B := fun j =>
    (norm_sub_le _ _).trans (add_le_add (u j (mem_univ _)) (b j))
  have l := prod_le_prod (s:=univ) (fun j _ => norm_nonneg _) (fun j _ => t j)
  rw [prod_const,card_univ,Fintype.card_fin] at l
  have y : 0 ≤ f i := norm_nonneg _
  refine l.trans ?_
  by_cases a : 1 ≤ f i
  · have h : 1 ≤ (⌊f i⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using a) : 1 ≤ ⌊f i⌋₊)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bin_lower g (p i) x i U a)
      (pow_nonneg (by positivity) _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith only [Nat.lt_floor_add_one (f i),h,mul_le_mul_of_nonneg_left h v]) n
  exact (pow_le_pow_left₀ (by positivity) (show f i+B ≤ 2+B by linarith) n).trans
    (le_mul_of_one_le_right (by positivity) (bin_pos _ _ _))

end YMCS.Marked.Shell
end
