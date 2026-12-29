import CrossoverFamily

/-!
# A bound at the inner cube holds uniformly on every fixed enlargement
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

theorem cube_bound (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (a : ∀ᶠ i in φ, ∃ r, Squared r (W i) ∧ 2*(r+1) < L i)
    (b : ∀ᶠ i in φ, markAt l G W L L L i ≤ C) (c : 0 ≤ C) :
    Probe φ G l L U W (2*C) := by
  refine ⟨by positivity,?_,?_⟩
  · filter_upwards [a] with i y
    obtain ⟨r,h,e⟩ := y
    exact ⟨r,h,by omega⟩
  intro T X Y t x y
  obtain ⟨V,v,e,j,k⟩ := common w t x y
  obtain ⟨_,s,h⟩ := p.adequate.exists
  filter_upwards [a,b,v.frame s h,v.ratio.eventually_lt_const (by norm_num : (1:ℝ)<2),
    e,j,k] with i u g z q r x₀ y₀
  obtain ⟨r₀,f,a₀⟩ := u
  have l : L i ≤ T i := by have := r.1;omega
  have m : L i ≤ X i := by have := x₀.1;omega
  have n : L i ≤ Y i := by have := y₀.1;omega
  exact (z.nested f a₀ le_rfl le_rfl le_rfl m n l x₀.2 y₀.2 r.2).trans
    ((mul_le_mul_of_nonneg_left g (pow_nonneg (exp_pos _).le _)).trans
      (mul_le_mul_of_nonneg_right q.le c))

#print axioms cube_bound

end YMCS.Five.Exterior.Counts.Crossover
