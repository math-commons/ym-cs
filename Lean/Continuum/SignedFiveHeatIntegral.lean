import SignedFiveHeated
/-! Expand a single mild factor in the signed integral before taking norms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {H : Field N → ℂ}

def binned (β : ℝ) (x : Site N) (H G : Field N → ℂ) (j : ℕ) :=
  fun U => heatBin β j H (slide (x-pivot N) U) * G U

lemma bin_charge (a : 0 < β) (g : Charged n t G) (b₀ : HeatFactor H) (x : Site N) (j : ℕ) :
    Charged (n+1) (binLevel β j+t) (binned β x H G j) :=
  g.insert x (b₀.box a j) (by unfold binLevel; positivity) (b₀.rare a j)

lemma bin_integral (a : 0 < β) (k : ℤ) (f₀ : LocalWord m F) (g : Charged n t G)
    (b₀ : HeatFactor H) (x : Site N) :
    Torus.expectation β k (fun U => H (slide (x-pivot N) U) * F U * G U) =
      ∑ j ∈ range (⌊β⌋₊+1), (binFee β j:ℂ) *
        Torus.expectation β k (fun U => F U * binned β x H G j U) := by
  let Z₁ (j : ℕ) (U : Field N) := density β k U * (F U * binned β x H G j U)
  have v (j : ℕ) : Integrable (Z₁ j) (prior N) := by
    have h₀ := (bin_charge a g b₀ x j).word
    exact integ β k (f₀.meas.mul h₀.meas) fun U => by
      rw [norm_mul]
      exact mul_le_one₀ (f₀.small _) (norm_nonneg _) (h₀.small _)
  have y (U : Field N) : density β k U * (H (slide (x-pivot N) U) * F U * G U) =
      ∑ j ∈ range (⌊β⌋₊+1), (binFee β j:ℂ) * Z₁ j U := by
    rw [b₀.expand a,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by unfold Z₁ binned; ring
  simp only [Torus.expectation,y]
  rw [integral_finsetSum _ fun j _ => (v j).const_mul _,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,mul_div_assoc]

end YMCS.Marked.Shell.LocalPhase
end
