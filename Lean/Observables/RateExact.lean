import RateUnsplit

/-!
# Zero rates give the exact eventual thermodynamic rank and its sector split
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

lemma nat_stable (y : Tendsto (fun i => (T i:ℝ)) φ (𝓝 (k:ℝ))) :
    ∀ᶠ i in φ, T i = k := by
  filter_upwards [y.eventually (gt_mem_nhds (lt_add_one (k:ℝ))),
    y.eventually (lt_mem_nhds (sub_one_lt (k:ℝ)))] with i a b
  have c : T i < k+1 := by exact_mod_cast a
  have d : k < T i+1 := by exact_mod_cast (sub_lt_iff_lt_add.mp b)
  omega

theorem Parameters.split [φ.NeBot] (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Frozen.FixedRank φ G l k)
    (e : Choice.Converges φ (firstVolume l G) (mixture h.S q₀)) (p : Probability q₀) :
    ∀ᶠ j in φ, ∀ i, (P.permanent (G j).a i:ℝ) = k*q₀ i := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨n,y⟩ := u.counts h v p e i
  have t := P.permanent_limit v u e p i
  rw [← y] at t
  exact (nat_stable t).mono fun _ a => (congrArg Nat.cast a).trans y

def Parameters.zeros (a : ℝ) := ∑ i, P.permanent a i

theorem Parameters.zero_count (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Frozen.FixedRank φ G l k) : ∀ᶠ j in φ, P.zeros (G j).a = k := by
  apply Frozen.eventual_of_ultra
  intro V b
  obtain ⟨t,q,_,_,m,p,_,e⟩ := Frozen.classify h v b
  have a := m.unique (u.filter_mono b)
  subst t
  filter_upwards [P.split (v.mono_left b) m e p] with j d
  apply Nat.cast_injective (R:=ℝ)
  rw [zeros,Nat.cast_sum,sum_congr rfl (fun i _ => d i),paid_sum p]

#print axioms nat_stable
#print axioms Parameters.split
#print axioms Parameters.zero_count

end YMCS.Marked.Corner.Clover.Rate
