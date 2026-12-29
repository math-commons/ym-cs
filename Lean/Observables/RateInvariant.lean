import RateSectorList

/-!
# The rate list is intrinsic to a sector for a fixed clover reconstruction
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

open Five.Exterior.Counts.Crossover (level count longer_volume)
variable {U₀ : Fin d → ℝ}

variable {u v z₁ : α → ℝ} {B C : ℝ → Fin m → ℝ}

open Asymptotics

variable {f₁ : Mesh 1 → ℝ} {p₁ : Fin n} {R₁ : Fin n → StateWord}

def Close (φ : Filter α) (G : α → Mesh 1) (f f₁ : Mesh 1 → ℝ) :=
  ∀ V : Ultrafilter α, ↑V ≤ φ → ∀ H L, Scale (↑V) H L →
    (∀ i, (H i).a = (G i).a) → Tendsto (fun i => f₁ (H i) - f (H i)) (↑V) (𝓝 0)

lemma Resolves.congr (b : Resolves φ G f B)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (e : Close φ G f f₁) :
    Resolves φ G f₁ B := by
  intro V h T t
  obtain ⟨a,p,y,c⟩ := b V h T t
  refine ⟨a,p,fun j => ?_,c⟩
  have z := (cube_scale (v.mono_left h) t).longer (Nat.succ_pos j.val)
  simpa only [sub_add_cancel,zero_add,cubesAt] using (e V h _ _ z.1 (fun _ => rfl)).add (y j)

lemma measure_close (D : RealTest h.S p₀ R) (D₁ : RealTest h.S p₁ R₁) (i : Fin n) :
    Close φ G (measure D i) (measure D₁ i) := by
  intro V _ H L g _
  obtain ⟨_,_,a⟩ := read_scale g h
  simpa only [sub_self] using (read_measure a D₁ i).sub (read_measure a D i)

theorem invariant (u : Least l d) (D : RealTest h.S p₀ R) (D₁ : RealTest h.S p₁ R₁)
    (i : Fin n) (w : d * h.S.weight i = (m:ℝ))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (j : Fin m) :
    (fun t => coefficient (measure D i) j (G t).a) ~[φ]
      (fun t => coefficient (measure D₁ i) j (G t).a) := by
  have a := sector_resolves u D i w v
  have e := a.congr v (measure_close D D₁ i)
  have y := fun j => coefficient_limit u D i w j v
  have z : ∀ x j, 0 ≤ localRates D i m x j := fun _ _ => coefficient_nn _ _ _
  exact (identify_sector u D i w v (a.sort y z) j).symm.trans
    (identify_sector u D₁ i w v (e.sort y z) j)

#print axioms Resolves.congr
#print axioms measure_close
#print axioms invariant

end YMCS.Marked.Corner.Clover.Rate
