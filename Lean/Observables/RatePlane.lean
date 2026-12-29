import RateExact

/-!
# The zero rates alone predict the complete volume-first hierarchy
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

def Parameters.frozenShare (a : ℝ) := fun i => (P.permanent a i:ℝ) / P.zeros a

theorem Parameters.rank (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    ∀ᶠ j in φ, ∃ μ, Thermodynamic (beta 1 (G j).a) l (P.zeros (G j).a) μ := by
  apply Frozen.eventual_of_ultra
  intro V b
  obtain ⟨k,_,_,_,u,_⟩ := Frozen.classify h v b
  filter_upwards [P.zero_count (v.mono_left b) u,u] with i e m
  rwa [e]

theorem Parameters.frozen [φ.NeBot] (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (u : Frozen.FixedRank φ G l k)
    (e : Choice.Converges φ (firstVolume l G) (mixture h.S q₀)) (p : Probability q₀)
    (t : 0 < k) :
    ∀ᶠ j in φ, P.frozenShare (G j).a = q₀ := by
  filter_upwards [P.zero_count v u,P.split v u e p] with j a b
  funext i
  rw [frozenShare,b i,a,mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0)]

theorem Parameters.volume (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : Periodic.Agrees φ (firstVolume l G) J₀ x₀) :
    Tendsto (fun i => J₀ i - mixture h.S (P.frozenShare (G i).a) x₀)
      φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V b
  obtain ⟨k,q,t,_,u,p,_,e⟩ := Frozen.classify h v b
  have w := (a.refine b).read e
  have z := w.sub (tendsto_const_nhds (x:=mixture h.S q x₀))
  rw [sub_self] at z
  refine z.congr' ?_
  filter_upwards [P.frozen (v.mono_left b) u e p t] with j d
  rw [d]

theorem Parameters.plane (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (t : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    {p : Fin m → Label} (b : Upper (InfiniteBox.shift ⟨p,ξ⟩ u₀)) :
    Tendsto (fun i => Discrete.planeMesh l p ξ (O i) -
      mixture h.S (P.frozenShare (O i).grid.a) ⟨_,_,b⟩) φ (𝓝 0) :=
  P.volume v (Periodic.first_moving h v t b)

#print axioms Parameters.rank
#print axioms Parameters.frozen
#print axioms Parameters.volume
#print axioms Parameters.plane

end YMCS.Marked.Corner.Clover.Rate
