import CrossoverFloor

/-!
# One missing copy fixes the complete marked law from the two endpoints and the partition sum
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

open InfiniteBox
open InfiniteBox.Frozen (FixedRank)
open InfiniteBox.Selected (Model)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r N : ℕ}

open InfiniteBox.Choice (Probability mixture)
open InfiniteBox.Periodic (regulator firstVolume)
open InfiniteBox.Frozen (Partition)
open ThermalBound (Scalar)
variable {q q' : Fin N → ℝ} {s₀ : Fin N → ℕ} {𝓗 : Model l r N F ψ R₀}

def blend (s : ℕ) (z : ℝ) (u v : ℂ) : ℂ :=
  (((s:ℂ)+1-z)*(s*u) + ((z:ℂ)-s)*((s+1:ℂ)*v)) / (z:ℂ)

lemma blend_tendsto {U V : α → ℂ} {Z : α → ℝ} {u v : ℂ} (s : ℕ)
    (a : Tendsto U φ (𝓝 u)) (b : Tendsto V φ (𝓝 v)) (c : Tendsto Z φ (𝓝 z))
    (p : 0 < z) : Tendsto (fun i => blend s (Z i) (U i) (V i)) φ (𝓝 (blend s z u v)) := by
  have e := (Complex.continuous_ofReal.tendsto z).comp c
  unfold blend
  exact (((e.const_sub _).mul (a.const_mul _)).add
    ((e.sub_const _).mul (b.const_mul _))).div e (Complex.ofReal_ne_zero.mpr p.ne')

lemma one_blend (a : Clover.Passage φ G 𝓗 d s z q q') (p : Scalar l d)
    (b : Partition 𝓗.S d s₀) (e : d = s+1) (x : StateWord) :
    mixture 𝓗.S q' x = blend s z (mixture 𝓗.S q x) (Choice.mean l x) := by
  haveI := a.live
  obtain ⟨_,_,t⟩ := a.fixed.exists
  have y : 0 < z := lt_of_lt_of_le (by exact_mod_cast t.rank : 0 < (s:ℝ)) a.range.1
  rw [blend,(Choice.reference 𝓗.scalar 𝓗.theory 𝓗.rep 𝓗.S).2,
    eq_div_iff (Complex.ofReal_ne_zero.mpr y.ne')]
  simp only [mixture,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have w := congrArg Complex.ofReal (a.line p b e i)
  rw [e] at w
  push_cast at w
  linear_combination Choice.character 𝓗.S i x * w

#print axioms blend_tendsto
#print axioms one_blend

end YMCS.Five.Exterior.Counts.Crossover
