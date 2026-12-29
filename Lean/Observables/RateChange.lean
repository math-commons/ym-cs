import RateRecovery

/-!
# Stability of regularity and the last crossing under vanishing measurement errors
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

open Five.Exterior.Counts (excessAt)
open Five.Exterior.Counts.Crossover (ListBound)

def Substitute (V : Ultrafilter α) (f f₁ : Mesh 1 → ℝ) :=
  ∀ {G : α → Mesh 1} {L}, Scale (↑V) G L →
    Tendsto (fun i => f₁ (G i) - f (G i)) (↑V) (𝓝 0)

lemma Row.change (a₀ : Row V G f a) (p : Substitute V f f₁) : Row V G f₁ a := by
  refine ⟨a₀.sorted,fun g b => ⟨(a₀.read g b).1,?_⟩⟩
  simpa only [zero_add,sub_add_cancel] using (p b.1).add (a₀.read g b).2

lemma Regular.change (a₀ : Regular V f m) (p : Substitute V f f₁) : Regular V f₁ m := by
  constructor
  · intro G L g
    obtain ⟨_,c⟩ := a₀.rows g
    exact ⟨_,c.change p⟩
  intro G H L T x y g w e u r s
  apply a₀.ordered g w e u
  · simpa only [sub_zero,sub_sub_cancel] using r.sub (p g)
  simpa only [sub_zero,sub_sub_cancel] using s.sub (p w)

lemma Reaches.change (a₀ : Reaches V G f m)
    (p : Substitute V f f₁) :
    Reaches V G f₁ m := by
  obtain ⟨T,t,w⟩ := a₀
  exact ⟨T,t,w.change p⟩

lemma change_limit (u : Least l d) (D : RealTest h.S p₀ R) (i : Fin n)
    (w : d * h.S.weight i = (m:ℝ)) (p : Substitute V (measure D i) f)
    (g : Scale (↑V) G L) (a₀ : Row V G (measure D i) a) (j : Fin m) :
    Tendsto (fun t => entry f j (G t).a (size (G t))) (↑V) (𝓝 (a j)) := by
  have r := (regular V u D i w).change p
  have b := center_peer g
  obtain ⟨_,v⟩ := r.rows b.1
  have e := (a₀.change p).comparable v g b
  rw [show powered a 1 = a by funext; simp [powered]] at e
  rw [e] at v
  have q := (reaches u D i w b.1.spacing).change p
  exact (r.term_limit b.1 v q j).congr fun _ => (entry_eq ..).symm

#print axioms Row.change
#print axioms Regular.change
#print axioms Reaches.change
#print axioms change_limit

end YMCS.Marked.Corner.Clover.Rate
