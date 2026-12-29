import RateSpacing

/-!
# A sector law with spacing-dependent parameters on the original filter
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

theorem coefficient_limit (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) (j : Fin m)
    (g : Tendsto (fun s => (G s).a) φ (𝓝 0)) :
    Tendsto (fun s => coefficient (measure D i) j (G s).a) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V p
  have q : Tendsto (fun s => (center (G s)).a) (↑V) (𝓝 0) :=
    (g.mono_left p).congr fun _ => (anchor_eq _).symm
  exact ((reaches u D i v q).small q j).congr fun _ => (coefficient_eq ..).symm

lemma entry_limit (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) (g : Scale (↑V) G L) (p : Row V G (measure D i) a)
    (j : Fin m) :
    Tendsto (fun s => entry (measure D i) j (G s).a (size (G s))) (↑V) (𝓝 (a j)) := by
  have r := regular V u D i v
  have w := center_peer g
  obtain ⟨b,z⟩ := r.rows w.1
  have x := p.comparable z g w
  rw [show powered a 1 = a by funext; simp [powered]] at x
  subst b
  exact (r.term_limit w.1 z (reaches u D i v w.1.spacing) j).congr fun _ => (entry_eq ..).symm

def contribution (D : RealTest h.S p₀ R) (i : Fin n) (m : ℕ) (a X : ℝ) :=
  ∑ j : Fin m, entry (measure D i) j a X

theorem contribute (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (v : d * h.S.weight i = (m:ℝ)) (g : Scale φ G L)
    (e : Reading φ G h z q₀) :
    Tendsto (fun s => contribution D i m (G s).a (size (G s))) φ (𝓝 (z*q₀ i)) := by
  rw [tendsto_iff_ultrafilter]
  intro V p
  obtain ⟨a,t⟩ := (regular V u D i v).rows (g.refine p)
  rw [tendsto_nhds_unique ((read_measure e D i).mono_left p) (t.at_one (g.refine p))]
  exact tendsto_finsetSum _ fun j _ => entry_limit u D i v (g.refine p) t j

#print axioms coefficient_limit
#print axioms entry_limit
#print axioms contribute

end YMCS.Marked.Corner.Clover.Rate
