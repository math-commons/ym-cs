import RateFull

/-!
# Choose the last cube above one half for a single ordered entry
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

open Torus.Bridge.Chart (dim)
variable {w : Mesh 1}

def above (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) :=
  {t : ℕ | 1/2 < estimate m f (cubeAt w t) j}

def lastAt (f : Mesh 1 → ℝ) (j : Fin m) (w : Mesh 1) := sSup (above f j w)

def lastIndex (f : Mesh 1 → ℝ) (j : Fin m) (G : α → Mesh 1) (i : α) :=
  lastAt f j (G i)

def lastBox (f : Mesh 1 → ℝ) (j : Fin m) (G : α → Mesh 1) :=
  cubesAt G (lastIndex f j G)

lemma brackets (v : BddAbove (above f j w)) (b : (above f j w).Nonempty) :
    1/2 < estimate m f (cubeAt w (lastAt f j w)) j ∧
    estimate m f (cubeAt w (lastAt f j w+1)) j ≤ 1/2 :=
  ⟨Nat.sSup_mem b v,le_of_not_gt fun e => (Nat.lt_succ_self _).not_ge (le_csSup v
    (show lastAt f j w + 1 ∈ above f j w from e))⟩

lemma Reaches.high (r : Reaches V G f m)
    (v : Tendsto (fun i => (G i).a) (↑V) (𝓝 0)) (j : Fin m) :
    ∃ T : α → ℕ, Tendsto (fun i => (G i).a*T i) (↑V) atTop ∧
      ∀ᶠ i in (V:Filter α), T i ∈ above f j (G i) := by
  obtain ⟨T,t,g⟩ := r
  exact ⟨T,t,(tendsto_pi_nhds.mp (g.here (cube_scale v t)) j).eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))⟩

lemma Reaches.late (r : Reaches V G f m)
    (v : Tendsto (fun i => (G i).a) (↑V) (𝓝 0))
    (e : ∀ᶠ i in (V:Filter α), BddAbove (above f j (G i))) :
    Tendsto (fun i => (G i).a*lastIndex f j G i) (↑V) atTop := by
  obtain ⟨T,t,g⟩ := r.high v j
  exact tendsto_atTop_mono' _ ((e.and g).mono fun i p =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_csSup p.1 p.2)) (G i).pos.le) t

#print axioms brackets
#print axioms Reaches.high
#print axioms Reaches.late

end YMCS.Marked.Corner.Clover.Rate
