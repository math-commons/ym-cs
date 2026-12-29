import CircuitDecay

/-!
# Changing integer period counts while keeping the mesh and the same reference
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
open Torus Torus.ShortTrace Torus.ObservationGrid
open Torus.Bridge Chart
open Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts
open Five.Exterior.Counts.Crossover (Scale count)
open InfiniteBox.Discrete (number)
open Clover (Domain bulkWeight)
open Freeze (With Supported)
open Stress (bareList bare_valid unitWeight)
variable {l d p k n m : ℕ} {σ B : ℝ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι} {G : ι → Mesh 1}
variable {L U T X Y J K R S D M : ι → ℕ}
variable {F₀ G₀ : ι → Chart.Input → ℂ}

def resize (w : Mesh 1) (a b t : ℕ) : Mesh 1 :=
  ⟨w.a,w.pos,fun i => ⟨max 2 (dim t a b i).val,by omega⟩,
    fun _ => le_max_left _ _,w.ref,w.ref_count,w.nearest⟩

def boxes (G : ι → Mesh 1) (X Y T : ι → ℕ) (i : ι) := resize (G i) (X i) (Y i) (T i)

lemma resize_same (w : Mesh 1) {a b t : ℕ} (x : 2 ≤ a) (y : 2 ≤ b) (z : 2 ≤ t) :
    (resize w a b t).sides = dim t a b := by
  funext i
  apply Subtype.ext
  change max 2 _ = _
  apply max_eq_right
  fin_cases i
  · exact le_max_of_le_right x
  · exact le_max_of_le_right y
  exact le_max_of_le_right z

lemma resize_count (w : Mesh 1) {a b t : ℕ} (x : 2 ≤ a) (y : 2 ≤ b) (z : 2 ≤ t) :
    number (resize w a b t) 0 = a ∧ number (resize w a b t) 1 = b ∧
    number (resize w a b t) 2 = t := by
  unfold number
  rw [resize_same w x y z]
  exact ⟨max_eq_right (by omega : 1 ≤ a),max_eq_right (by omega : 1 ≤ b),height _ _ (by omega)⟩

lemma InRange.thick (x : InRange φ L X) (g : lengthens φ G L) : ∀ᶠ i in φ, 2 ≤ X i := by
  filter_upwards [x.choose_spec,g.live] with i p u
  omega

lemma Setting.scale (a : Setting V G L l d σ) (x : InRange (↑V) L X)
    (y : InRange (↑V) L Y) (t : InRange (↑V) L T) :
    Scale (↑V) (boxes G X Y T) L := by
  obtain ⟨j,u⟩ := x
  obtain ⟨k,v⟩ := y
  obtain ⟨m,w⟩ := t
  refine ⟨a.fine,a.wide,j+k+m,?_⟩
  filter_upwards [a.wide.live,u,v,w] with i e b c f
  obtain ⟨p,q,r⟩ := resize_count (G i) (by omega : 2 ≤ X i)
    (by omega : 2 ≤ Y i) (by omega : 2 ≤ T i)
  intro o
  unfold boxes
  fin_cases o
  · change number _ 0 ∈ _
    rw [p]
    exact ⟨b.1,b.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · change number _ 1 ∈ _
    rw [q]
    exact ⟨c.1,c.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  change number _ 2 ∈ _
  rw [r]
  exact ⟨f.1,f.2.trans (Nat.mul_le_mul_right _ (by omega))⟩

#print axioms resize_same
#print axioms resize_count
#print axioms InRange.thick
#print axioms Setting.scale

end YMCS.Marked.Corner.Circuit
