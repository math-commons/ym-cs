import RateList

/-!
# Every reference entry is present on some growing cubes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r : ℕ} {h : Model l r n F ψ R₀} {p₀ i₀ : Fin n} {R : Fin n → StateWord}
open Periodic (RealTest regulator)
variable {D : RealTest h.S p₀ R} {q₀ : Fin n → ℝ}
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ}

lemma Sorted.full (u : Sorted a) (e : ∑ i, a i = (m:ℝ)) : a = fun _ => 1 := by
  have g : ∑ i, a i = ∑ _ : Fin m, (1:ℝ) := by simpa using e
  exact funext fun i => (sum_eq_sum_iff_of_le (fun j _ => (u.unit j).2)).mp g i (mem_univ i)

def Reaches (V : Ultrafilter α) (G : α → Mesh 1) (f : Mesh 1 → ℝ) (m : ℕ) :=
  ∃ T : α → ℕ, Tendsto (fun i => (G i).a*T i) (↑V) atTop ∧
    Row V (cubesAt G T) f (fun _ : Fin m => 1)

theorem reaches (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) (a₀ : Tendsto (fun j => (G j).a) (↑V) (𝓝 0)) :
    Reaches V G (measure D i) m := by
  obtain ⟨k,q,_,b,g⟩ := refine_law h a₀ u (V₀:=V) le_rfl
  obtain ⟨T,t,y⟩ := all_thresholds u a₀ g.rank (Nat.cast_le.mpr b) le_rfl
  have s := cube_scale a₀ t
  obtain ⟨_,p,c⟩ := read_scale s h
  have w : Reading (↑V) (cubesAt G T) h d p := ⟨c.prob,y,c.hierarchy⟩
  have e : Occurs V G h d p := ⟨_,_,s,.of_forall fun _ => rfl,w⟩
  have r := e.unique (g.corners b).2
  obtain ⟨a,j⟩ := (regular V u D i v).rows s
  have q₀ := tendsto_nhds_unique (j.at_one s) (read_measure w D i)
  rw [r,v] at q₀
  rw [j.sorted.full q₀] at j
  exact ⟨T,t,j⟩

#print axioms Sorted.full
#print axioms reaches

end YMCS.Marked.Corner.Clover.Rate
