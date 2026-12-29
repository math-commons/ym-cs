import RateModel

/-!
# The same d rates predict both the unmarked trace and the moving marked hierarchy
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

lemma Parameters.cost_limit (g : Scale φ G L) (e : Reading φ G h z q₀) :
    Tendsto (fun i => P.price (G i).a (size (G i))) φ (𝓝 z) := by
  have y := tendsto_finsetSum univ fun i _ =>
    contribute P.least D i (P.counts i) g e
  rw [paid_sum e.prob] at y
  exact y

lemma Parameters.proportions [φ.NeBot] (g : Scale φ G L) (e : Reading φ G h z q₀) :
    Tendsto (fun i => P.share (G i).a (size (G i))) φ (𝓝 q₀) := by
  have z₀ : 0 < z := zero_lt_one.trans_le e.lower
  refine tendsto_pi_nhds.mpr fun i => ?_
  have t := (contribute P.least D i (P.counts i) g e).div (P.cost_limit g e) z₀.ne'
  rw [mul_div_cancel_left₀ _ z₀.ne'] at t
  exact t

theorem Parameters.partition (g : Scale φ G L) :
    Tendsto (fun i => bulkWeight l (G i) - P.price (G i).a (size (G i))) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,e⟩ := read_scale (g.refine v) h
  simpa only [sub_self] using e.partition.sub (P.cost_limit (g.refine v) e)

theorem Parameters.follows (g : Scale φ G L)
    (a : Periodic.Agrees φ (regulator l G) J₀ x₀) :
    Tendsto (fun i => J₀ i - mixture h.S (P.share (G i).a (size (G i))) x₀)
      φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V v
  obtain ⟨_,_,e⟩ := read_scale (g.refine v) h
  simpa only [sub_self] using ((a.refine v).read e.hierarchy).sub
    (Periodic.mixture_tends (P.proportions (g.refine v) e) h.S x₀)

theorem Parameters.moving (g : Scale φ (fun i => (O i).grid) L)
    (t : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    {p : Fin m → Label} (b : Upper (InfiniteBox.shift ⟨p,ξ⟩ u₀)) :
    Tendsto (fun i => Torus.reading 1 l p (O i) -
      mixture h.S (P.share (O i).grid.a (size (O i).grid)) ⟨_,_,b⟩) φ (𝓝 0) :=
  P.follows g (Periodic.joint h (grows_of_scale g) t b)

theorem rational_rates (h : Model l r n F ψ R₀) (w : Least l d) :
    ∃ (Q : Fin n → Mass.Trial) (j : Fin n) (T : RealTest h.S j (Mass.word ∘ Q)),
       Nonempty (Parameters d T) := by
  obtain ⟨Q,j,⟨T⟩⟩ := Periodic.real_rational h
  exact ⟨Q,j,T,parameters w T⟩

#print axioms Parameters.cost_limit
#print axioms Parameters.proportions
#print axioms Parameters.partition
#print axioms Parameters.follows
#print axioms Parameters.moving
#print axioms rational_rates

end YMCS.Marked.Corner.Clover.Rate
