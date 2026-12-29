import RateGlobal

/-!
# The iterated thermodynamic filter is a bounded-aspect scaling regime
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
variable {W : α → Mesh 1}

variable {J₀ : α → ℂ} {x₀ : StateWord}
variable {O : α → Observation 1 m} {ξ : Locations m} {u₀ : Period}
variable (P : Parameters d D)

open Periodic (expandAt tiled firstVolume)
open Discrete (number from_bind bind_limit)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Five.Exterior.Counts (Thermodynamic)
variable {μ : ℝ} {w : Mesh 1}

def halfCount (i : α × ℕ) := i.2 / 2

lemma tile_scale (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Scale (φ.bind expandAt) (tiled G) halfCount := by
  refine ⟨v.comp (Periodic.expand_fst φ),tendsto_atTop.2 fun x => ?_,3,?_⟩
  · refine eventually_bind.mpr (.of_forall fun i => eventually_map.mpr ?_)
    have t : Tendsto (fun j : ℕ => j/2) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop (2*n)).mono fun _ b => by omega
    have a := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp t
    exact (a.const_mul_atTop (G i).pos).eventually (eventually_ge_atTop x)
  refine eventually_bind.mpr (.of_forall fun i => eventually_map.mpr ?_)
  filter_upwards [eventually_ge_atTop 2] with j b d
  change max 2 j ∈ Set.Icc (2*(j/2)) (3*(j/2))
  exact ⟨by omega,by omega⟩

lemma tile_cost (a : Thermodynamic (beta 1 w.a) l k μ) :
    Tendsto (fun j => bulkWeight l (retile w j)) atTop (𝓝 (k:ℝ)) := by
  have e := a.cubes.rexp
  rw [Real.exp_log (by exact_mod_cast a.rank : 0 < (k:ℝ))] at e
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j p
  simp only [bulkWeight,number,retile,max_eq_right p]
  rfl

theorem tile_reading (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Frozen.FixedRank φ G l k)
    (e : Choice.Converges φ (firstVolume l G) (mixture h.S q₀)) (p : Probability q₀) :
    Reading (φ.bind expandAt) (tiled G) h k q₀ := by
  refine ⟨p,bind_limit ?_ (tendsto_const_nhds (x:=(k:ℝ))),fun x =>
    bind_limit (Periodic.tile_words h.scalar v x) (e x)⟩
  filter_upwards [u] with i z
  obtain ⟨_,a⟩ := z
  rw [expandAt,tendsto_map'_iff]
  exact tile_cost (w:=G i) (l:=l) a

#print axioms tile_scale
#print axioms tile_cost
#print axioms tile_reading

end YMCS.Marked.Corner.Clover.Rate
