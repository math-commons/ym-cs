import CrossoverBlend

/-!
# Predict a joint clover reading without assuming convergence of either input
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

def Least (l d : ℕ) := ∀ j, Scalar l j ↔ d ≤ j

lemma Least.domain (g : Least l d) : ∃ σ, Clover.Domain l d σ := by
  obtain ⟨P,z,j,μ,f,a,b,c,h⟩ := (g d).mpr le_rfl
  have y := le_antisymm b ((g j).mp ⟨P,z,j,μ,f,a,le_rfl,c,h⟩)
  subst j
  have v : 0 < (d:ℝ) := by exact_mod_cast a
  have t : 0 < μ/2/(d:ℝ) := by positivity
  exact ⟨_,a,t,restart f a h t (by rw [mul_div_cancel₀ _ v.ne']; exact half_lt_self c)⟩

lemma Least.counts (g : Least l d) (h : Model l r N F ψ R₀) :
    ∃ c, Partition h.S d c := by
  obtain ⟨c,e⟩ := Quantized.sharp_partition g h.theory h.rep h.S
  exact ⟨c,e⟩

theorem predict (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (g : Least l d) (h : Model l r N F ψ R₀) (b : FixedRank φ G l s)
    (e : d = s+1) (x : StateWord) :
    Tendsto (fun i => regulator l G i x -
      blend s (bulkWeight l (G i)) (firstVolume l G i x) (Choice.mean l x)) φ (𝓝 0) := by
  obtain ⟨_,c⟩ := g.counts h
  rw [tendsto_iff_ultrafilter]
  intro V a
  obtain ⟨m,Z,q,q',_,_,u,t⟩ := Clover.window_passage w p h a
  have j := t.fixed.unique (b.filter_mono a)
  subst m
  have k := blend_tendsto s (t.before x) (tendsto_const_nhds (x:=Choice.mean l x))
    t.partition (zero_lt_one.trans_le u)
  have v := (t.during x).sub k
  rwa [one_blend t ((g d).mpr le_rfl) c e x,sub_self] at v

#print axioms Least.domain
#print axioms Least.counts
#print axioms predict

end YMCS.Five.Exterior.Counts.Crossover
