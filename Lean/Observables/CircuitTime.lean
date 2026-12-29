import CircuitSpatial

/-!
# Spatial cluster limits control time shifts at a fixed fraction of the perimeter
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

lemma Inputs.at_step (f : Inputs V G L l R F₀ G₀) (a : Setting V G L l d σ)
    (x : InRange (↑V) L X) (y : InRange (↑V) L Y) (t : InRange (↑V) L J)
    (s : 0 < n) (u : 2*n < p) :
    Separated V l d (coupling G) X Y R (stepAt J p) (stepAt J n) F₀ G₀ := by
  refine f.separated a x y (t.multiply (by omega)) ((t.multiply s).long a.wide) ?_
  filter_upwards [t.choose_spec] with i e
  have r := Nat.mul_le_mul_right (J i) (show 2*n+1 ≤ p by omega)
  rw [add_mul,one_mul,mul_assoc] at r
  unfold stepAt
  omega

def transverse (G : ι → Mesh 1) (l : ℕ) (X Y T : ι → ℕ) (F H : ι → Chart.Input → ℂ)
    (i : ι) (k : ℕ) :=
  atBox (coupling G i) l (Freeze.push 1 k (F i) * H i) (X i) (Y i) (T i)

theorem Inputs.transfer (f : Inputs V G L l R F₀ G₀)
    (g : Inputs V G L l S (spin F₀) (spin G₀)) (a : Setting V G L l d σ)
    (x : InRange (↑V) L X) (y : InRange (↑V) L Y) (t : InRange (↑V) L J)
    (u : ∀ᶠ i in (V:Filter ι), 4*L i ≤ Y i)
    (r : 2*(spanSize d+1) < p) (b : 0 < n) (e : 2*n < p)
    {w : ℂ} (v : Spatial (↑V) G (transverse G l X Y (stepAt J p) F₀ G₀) w) :
    Tendsto (readPair l (coupling G) X Y (stepAt J p) (stepAt J n) F₀ G₀) (↑V) (𝓝 w) := by
  have z : 0 < p := by omega
  have lane : Lane V l d (coupling G) X Y R (stepAt J p) J F₀ G₀ p := by
    refine ⟨z,.of_forall fun _ => rfl,a.heat x y (t.multiply z),?_,
      f.at_step a x y t (Nat.succ_pos _) r⟩
    simpa only [show stepAt J 1 = J by funext i;rw [stepAt,one_mul]] using f.at_step a x y t zero_lt_one (by omega : 2*1 < p)
  obtain ⟨M,m,h,q⟩ := diagonal (k:=d^2+2) a.wide (v.test a.fine a.wide)
  refine lane.transfer (f.at_step a x y t b e) M S ?_ ?_
  · intro j i₀ j₀
    refine g.separated a (t.multiply z) x y (m.mono (.of_forall fun _ =>
      Nat.le_mul_of_pos_left _ i₀)) ?_
    filter_upwards [u,h] with i h₀ h₁
    have h₂ := (Nat.mul_le_mul_right (M i) (Nat.mul_le_mul_left 2 j₀)).trans h₁
    rw [mul_assoc] at h₂
    unfold stepAt
    omega
  · intro j i₀ j₀
    refine (q j i₀ j₀).congr fun i => ?_
    simp only [readPair,transverse,placed,stepAt,Pi.zero_apply,Freeze.push_zero]

#print axioms Inputs.at_step
#print axioms Inputs.transfer

end YMCS.Marked.Corner.Circuit
