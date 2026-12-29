import CircuitReverse

/-!
# A strip plateau using only disjoint local comparisons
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

def distant (G : ι → Mesh 1) (l : ℕ) (X Y T D : ι → ℕ) (F H : ι → Chart.Input → ℂ)
    (i : ι) (k : ℕ) :=
  atBox (coupling G i) l (Freeze.push 2 (D i) (Freeze.push 1 k (F i)) * H i)
    (X i) (Y i) (T i)

theorem Inputs.recover (f : Inputs V G L l R F₀ G₀)
    (g : Inputs V G L l S (spin F₀) (spin G₀)) (a : Setting V G L l d σ)
    (x : InRange (↑V) L X) (y : InRange (↑V) L Y) (t : InRange (↑V) L J)
    (u : ∀ᶠ i in (V:Filter ι), 4*L i ≤ Y i)
    (r : 2*(spanSize d+1) < p) (b : 0 < n) (e : 2*n < p)
    (D : ι → ℕ) {w : ℂ} (v : ∀ j : ℕ, 0 < j →
      Spatial (↑V) G (distant G l X Y (stepAt J p) (stepAt D j) F₀ G₀) w) :
    Tendsto (readPair l (coupling G) X Y (stepAt J p) (stepAt J n) F₀ G₀) (↑V) (𝓝 w) := by
  have z : 0 < p := by omega
  have lane : Lane V l d (coupling G) X Y R (stepAt J p) J F₀ G₀ p := by
    refine ⟨z,.of_forall fun _ => rfl,a.heat x y (t.multiply z),?_,
      f.at_step a x y t (Nat.succ_pos _) r⟩
    simpa only [show stepAt J 1 = J by funext i;rw [stepAt,one_mul]] using f.at_step a x y t zero_lt_one (by omega : 2*1 < p)
  have vs (j : Fin (d^2+2)) := v (j.val+1) (by omega)
  obtain ⟨M,m,h,q⟩ := Spatial.together vs a.fine a.wide (d^2+2)
  have aux (j : ℕ) (i₀ : 0 < j) (j₀ : j ≤ d^2+2) :
      Separated V l d (coupling G) (stepAt J p) X S Y (stepAt M j) (spin F₀) (spin G₀) := by
    refine g.separated a (t.multiply z) x y (m.mono (.of_forall fun _ =>
      Nat.le_mul_of_pos_left _ i₀)) ?_
    filter_upwards [u,h] with i h₀ h₁
    have h₂ := (Nat.mul_le_mul_right (M i) (Nat.mul_le_mul_left 2 j₀)).trans h₁
    rw [mul_assoc] at h₂
    unfold stepAt
    omega
  refine lane.transfer (f.at_step a x y t b e) M S aux ?_
  intro j i₀ j₀
  have r₀ := (aux j i₀ j₀).recover D (w:=w)
  have h₀ : stepAt D 0 = 0 := funext fun _ => zero_mul _
  have c := readPair_turn lane.support.1 lane.support.2 l (coupling G) X Y
    (stepAt J p) (stepAt D 0) (stepAt M j)
  rw [h₀,placed_zero] at c
  refine (r₀ ?_).congr' c.symm
  intro k k₀ k₁
  have h₁ := q j i₀ j₀ ⟨k-1,by omega⟩
  simp only [Nat.sub_add_cancel k₀] at h₁
  exact h₁.congr' (readPair_turn lane.support.1 lane.support.2 l (coupling G)
    X Y (stepAt J p) (stepAt D k) (stepAt M j))

#print axioms Inputs.recover

end YMCS.Marked.Corner.Circuit
