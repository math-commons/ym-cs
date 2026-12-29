import RateTarget

/-!
# Identifiability up to relative error, including rates that vanish exactly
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

def Matched (φ : Filter α) (G : α → Mesh 1) (u v : α → ℝ) :=
  ∀ T : α → ℕ, Tendsto (fun i => (G i).a * T i) φ atTop →
    Tendsto (fun i => Real.exp (-(u i * size (cubeAt (G i) (T i)))) -
      Real.exp (-(v i * size (cubeAt (G i) (T i))))) φ (𝓝 0)

lemma Matched.symm (b : Matched φ G u v) : Matched φ G v u := by
  intro T t
  simpa only [neg_sub,neg_zero] using (b T t).neg

lemma Matched.positive (b : Matched φ G u v)
    (p : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (s : Tendsto v φ (𝓝 0)) (q : ∀ᶠ i in φ, 0 < v i) : u ~[φ] v := by
  obtain ⟨T,t,y⟩ := target_cube p s q
  have h := (b T t).add y.neg.rexp
  simp only [zero_add,sub_add_cancel] at h
  have e := (h.log (Real.exp_pos _).ne').neg
  simp only [Real.log_exp,neg_neg] at e
  rw [isEquivalent_iff_tendsto_one (q.mono fun _ a => a.ne')]
  have z := e.div y one_ne_zero
  rw [div_one] at z
  exact z.congr fun i => mul_div_mul_right _ _ (size_pos _).ne'

lemma Matched.relative (b : Matched (↑V) G u v)
    (p : Tendsto (fun i => (G i).a) (↑V) (𝓝 0))
    (s : Tendsto u (↑V) (𝓝 0)) (t : Tendsto v (↑V) (𝓝 0))
    (a : ∀ i, 0 ≤ u i) (e : ∀ i, 0 ≤ v i) : u ~[↑V] v := by
  rcases Ultrafilter.eventually_or (f:=V) |>.mp
      (.of_forall fun i => (a i).eq_or_lt) with y|y
  · rcases Ultrafilter.eventually_or (f:=V) |>.mp
        (.of_forall fun i => (e i).eq_or_lt) with z|z
    · exact isEquivalent_iff_exists_eq_mul.mpr ⟨fun _ => 1,tendsto_const_nhds,
        (y.and z).mono fun _ q => by simp only [Pi.mul_apply,one_mul,← q.1,← q.2]⟩
    exact b.positive p t z
  exact (b.symm.positive p s y).symm

lemma relative_of_ultra (b : ∀ V : Ultrafilter α, ↑V ≤ φ → u ~[↑V] v) :
    u ~[φ] v := by
  apply IsLittleO.of_bound
  intro c e
  exact Frozen.eventual_of_ultra fun V h => isLittleO_iff.mp (b V h) e

lemma relative_zeros (b : u ~[φ] v) : ∀ᶠ i in φ, u i = 0 ↔ v i = 0 := by
  obtain ⟨f,t,y⟩ := isEquivalent_iff_exists_eq_mul.mp b
  filter_upwards [t.eventually (lt_mem_nhds zero_lt_one),y] with i p q
  rw [q,Pi.mul_apply,mul_eq_zero,or_iff_right p.ne']

#print axioms Matched.symm
#print axioms Matched.positive
#print axioms Matched.relative
#print axioms relative_of_ultra
#print axioms relative_zeros

end YMCS.Marked.Corner.Clover.Rate
