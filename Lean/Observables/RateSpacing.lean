import RateEntry

/-!
# Choose one family of inverse-volume parameters using only the spacing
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

def anchor (w : Mesh 1) : Mesh 1 :=
  (show ∃ v : Mesh 1, v.a = w.a from ⟨w,rfl⟩).choose

lemma anchor_eq (w : Mesh 1) : (anchor w).a = w.a :=
  (show ∃ v : Mesh 1, v.a = w.a from ⟨w,rfl⟩).choose_spec

def center (w : Mesh 1) := replaceRef (anchor w) w

def coefficient (f : Mesh 1 → ℝ) (j : Fin m) (x : ℝ) :=
  if e : ∃ w : Mesh 1, w.a = x then decay f j e.choose else 0

lemma coefficient_nn (f : Mesh 1 → ℝ) (j : Fin m) (x : ℝ) : 0 ≤ coefficient f j x := by
  unfold coefficient
  split
  · exact decay_nn ..
  exact le_rfl

lemma coefficient_eq (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) :
    coefficient f j w.a = decay f j (center w) := by
  rw [coefficient,dif_pos (show ∃ v : Mesh 1, v.a = w.a from ⟨w,rfl⟩)]
  rfl

lemma size_center (w : Mesh 1) : size (center w) = size w := by
  unfold size center replaceRef
  simp only [anchor_eq]
  rfl

lemma center_peer (g : Scale φ G L) :
    Peer φ G (fun i => center (G i)) L 1 := by
  have e (i) : (center (G i)).a = (G i).a := anchor_eq _
  refine ⟨⟨g.spacing.congr fun i => (e i).symm,g.diverge.congr fun i => ?_,g.comparable⟩,
    .of_forall e,tendsto_const_nhds.congr fun i => ?_⟩
  · rw [e]
  exact (div_self (volume_pos (G i)).ne').symm

def entry (f : Mesh 1 → ℝ) (j : Fin m) (a X : ℝ) :=
  Real.exp (-(coefficient f j a*X))

lemma entry_eq (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) :
    entry f j w.a (size w) = term f j (center w) := by
  rw [entry,term,coefficient_eq,size_center]

#print axioms anchor_eq
#print axioms coefficient_nn
#print axioms coefficient_eq
#print axioms size_center
#print axioms center_peer
#print axioms entry_eq

end YMCS.Marked.Corner.Clover.Rate
