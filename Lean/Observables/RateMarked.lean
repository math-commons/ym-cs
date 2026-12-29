import RateOrder

/-!
# Read an unnormalized sector weight from fixed rational clover tests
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

def measure (D : RealTest h.S p₀ R) (i : Fin n) (w : Mesh 1) :=
  bulkWeight l w * D.decode (components D (sample l w)) i

lemma read_measure (v : Reading φ G h z q₀) (D : RealTest h.S p₀ R) (i : Fin n) :
    Tendsto (fun j => measure D i (G j)) φ (𝓝 (z*q₀ i)) := by
  have x := (D.cont.tendsto _).comp (v.sample D)
  have e : D.decode (components D (mixture h.S q₀)) = q₀ := D.exact _ v.prob
  rw [e] at x
  exact v.partition.mul (tendsto_pi_nhds.mp x i)

lemma sector_price (a₀ : Family V G l L d σ A₀) (u : Amplitudes V G L h A₀ C₀)
    (D : RealTest h.S p₀ R) (i : Fin n)
    (g : Scale (↑V) G T) (w : Peer (↑V) G H T z) :
    0 < z ∧ Tendsto (fun j => measure D i (H j)) (↑V)
      (𝓝 (series (bases A₀) (C₀ i) z)) := by
  have v := a₀.rescale g
  obtain ⟨q,b,e⟩ := v.law h w
  obtain ⟨p,t⟩ := v.limits _ _ w
  have y : Reading (↑V) H h (curve A₀ z) q := ⟨b.prob,t,e⟩
  rw [← (u.rescale a₀ g).price _ _ b]
  exact ⟨p,read_measure y D i⟩

lemma measure_ordered (g : Scale (↑V) G L) (w : Scale (↑V) H T)
    (e : ∀ᶠ j in (V:Filter α), (H j).a = (G j).a) (p : Far (↑V) G H)
    (v : Tendsto (fun j => measure D i₀ (G j)) (↑V) (𝓝 x))
    (u : Tendsto (fun j => measure D i₀ (H j)) (↑V) (𝓝 y)) : y ≤ x := by
  obtain ⟨_,_,a⟩ := read_scale g h
  obtain ⟨_,_,b⟩ := read_scale w h
  rw [tendsto_nhds_unique v (read_measure a D i₀),tendsto_nhds_unique u (read_measure b D i₀)]
  exact ordered_masses g w e a b (p.less.mono fun _ r => r.le) i₀

#print axioms read_measure
#print axioms sector_price
#print axioms measure_ordered

end YMCS.Marked.Corner.Clover.Rate
