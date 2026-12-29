import RateIdentify

/-!
# Rate identification in one sector, allowing any set of real clover tests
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

def localRates (D : RealTest h.S p₀ R) (i : Fin n) (m : ℕ) (x : ℝ) :=
  fun j : Fin m => coefficient (measure D i) j x

lemma sector_resolves (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (w : d * h.S.weight i = (m:ℝ)) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Resolves φ G (measure D i) (localRates D i m) := by
  intro V b T t
  have g := cube_scale (v.mono_left b) t
  obtain ⟨_,a⟩ := (regular V u D i w).rows g
  refine ⟨_,a.sorted,fun j => ?_,tendsto_pi_nhds.mpr fun j => entry_limit u D i w g a j⟩
  simpa only [Real.rpow_one,moments,cubesAt] using a.stretch g g.self _ (Nat.succ_pos j.val)

lemma moments_ordered (a : Fin m → ℝ) (x : ℝ) :
    moments (damp (ordered a) x) = moments (damp a x) :=
  funext fun j => ordered_sum a (fun z => Real.exp (-(z*x)) ^ (j.val+1))

lemma Resolves.sort (b : Resolves φ G f B)
    (s : ∀ j, Tendsto (fun i => B (G i).a j) φ (𝓝 0)) (e : ∀ a j, 0 ≤ B a j) :
    Candidate φ G f (fun a => ordered (B a)) := by
  refine ⟨fun _ => ordered_mono _,fun _ _ => e _ _,ordered_small (G:=G) s,?_⟩
  intro V h T t j
  obtain ⟨a,_,y,c⟩ := b V h T t
  have w := (y j).sub (tendsto_pi_nhds.mp (((moments_cont m).tendsto _).comp c) j)
  rw [sub_self] at w
  simp only [moments_ordered]
  exact w

theorem identify_sector (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (w : d * h.S.weight i = (m:ℝ)) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (p : Candidate φ G (measure D i) B) (j : Fin m) :
    (fun t => B (G t).a j) ~[φ] (fun t => coefficient (measure D i) j (G t).a) :=
  p.identify v (sector_resolves u D i w v) (fun j => coefficient_limit u D i w j v)
    (fun _ _ => coefficient_nn _ _ _) j

#print axioms sector_resolves
#print axioms moments_ordered
#print axioms Resolves.sort
#print axioms identify_sector

end YMCS.Marked.Corner.Clover.Rate
