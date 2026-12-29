import CircuitPlateau

/-!
# Common count scales for boxes and the shorter reflection tests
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

def lengthens (φ : Filter ι) (G : ι → Mesh 1) (X : ι → ℕ) :=
  Tendsto (fun i => (G i).a * X i) φ atTop

def InRange (φ : Filter ι) (L X : ι → ℕ) :=
  ∃ k : ℕ, ∀ᶠ i in φ, 2*L i ≤ X i ∧ X i ≤ k*L i

structure Setting (V : Ultrafilter ι) (G : ι → Mesh 1) (L : ι → ℕ) (l d : ℕ)
    (σ : ℝ) : Prop where
  domain : Domain l d σ
  fine : Tendsto (fun i => (G i).a) (↑V) (𝓝 0)
  wide : lengthens (↑V) G L

lemma lengthens.mono (a : lengthens φ G X) (b : ∀ᶠ i in φ, X i ≤ Y i) : lengthens φ G Y :=
  tendsto_atTop_mono' _ (b.mono fun i p =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p) (G i).pos.le) a

lemma lengthens.live (a : lengthens φ G X) : ∀ᶠ i in φ, 0 < X i := by
  unfold lengthens at a
  filter_upwards [a.eventually (eventually_gt_atTop 0)] with i p
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at p

lemma InRange.long (a : InRange φ L X) (b : lengthens φ G L) : lengthens φ G X :=
  b.mono (a.choose_spec.mono fun _ p => by omega)

lemma InRange.multiply (a : InRange φ L X) (p : 0 < n) :
    InRange φ L (stepAt X n) := by
  obtain ⟨k,u⟩ := a
  refine ⟨n*k,?_⟩
  filter_upwards [u] with i e
  rw [stepAt,mul_assoc]
  exact ⟨e.1.trans (Nat.le_mul_of_pos_left _ p),Nat.mul_le_mul_left _ e.2⟩

lemma InRange.fixed (φ : Filter ι) (L : ι → ℕ) (p : 2 ≤ n) :
    InRange φ L (stepAt L n) :=
  ⟨n,.of_forall fun _ => ⟨Nat.mul_le_mul_right _ p,le_rfl⟩⟩

lemma InRange.shorten (a : InRange φ L X) (p : ∀ᶠ i in φ, 2*L i ≤ Y i ∧ Y i ≤ X i) :
    InRange φ L Y := by
  obtain ⟨k,e⟩ := a
  exact ⟨k,(e.and p).mono fun _ u => ⟨u.2.1,u.2.2.trans u.1.2⟩⟩

def coupling (G : ι → Mesh 1) (i : ι) := beta 1 (G i).a

lemma coupling_pos (G : ι → Mesh 1) (i : ι) : 0 < coupling G i := by
  have v := (G i).pos
  unfold coupling beta
  positivity

#print axioms lengthens.mono
#print axioms lengthens.live
#print axioms InRange.long
#print axioms InRange.multiply
#print axioms InRange.fixed
#print axioms InRange.shorten
#print axioms coupling_pos

end YMCS.Marked.Corner.Circuit
