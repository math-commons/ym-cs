import CrossoverRange

/-!
# Use the same thermal window for three independently scaled lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

lemma enlarge {ρ : ℝ} (w : Corner.Clover.Window φ G L U ρ) (a : 0 < K) :
    Corner.Clover.Window φ G L (fun i => K*U i) ρ := by
  refine ⟨w.mesh,w.lower,w.sides.mono fun i t j =>
    ⟨(t j).1,(t j).2.trans (Nat.le_mul_of_pos_left _ a)⟩,?_⟩
  have v := w.small.const_mul (K:ℝ)
  rw [mul_zero] at v
  refine v.congr fun i => ?_
  simp only [aspect,Nat.cast_mul,mul_div_assoc,mul_assoc]

def Holds (φ : Filter α) (L U T : α → ℕ) :=
  ∀ᶠ i in φ, 2*L i ≤ T i ∧ T i ≤ U i

lemma Fits.below (p : Fits φ L U T) :
    ∃ j, ∀ K, j ≤ K → Holds φ L (fun i => K*U i) T := by
  obtain ⟨j,t⟩ := p
  exact ⟨j,fun _ a => t.mono fun i e => ⟨e.1,e.2.trans (Nat.mul_le_mul_right _ a)⟩⟩

lemma common {ρ : ℝ} (w : Corner.Clover.Window φ G L U ρ) (t : Fits φ L U T)
    (x : Fits φ L U X) (y : Fits φ L U Y) :
    ∃ U', Corner.Clover.Window φ G L U' ρ ∧ Holds φ L U' T ∧ Holds φ L U' X ∧ Holds φ L U' Y := by
  obtain ⟨a,p⟩ := t.below
  obtain ⟨b,q⟩ := x.below
  obtain ⟨c,r⟩ := y.below
  exact ⟨_,enlarge w (by omega : 0 < a+b+c+1),p _ (by omega),q _ (by omega),r _ (by omega)⟩

lemma price_zero (w : Corner.Clover.Window φ G L U (stretch d σ)) :
    Tendsto (fun i => U i / (L i:ℝ) * toll d (σ*(G i).a) (L i)) φ (𝓝 0) := by
  have p := w.small.mul_const (15*Real.log (d+1:ℝ))
  rw [zero_mul] at p
  refine p.congr fun i => ?_
  simp only [toll,aspect,stretch_eq d σ,stretch_eq d (σ * (G i).a),mul_assoc]
  ring

#print axioms enlarge
#print axioms Fits.below
#print axioms common
#print axioms price_zero

end YMCS.Five.Exterior.Counts.Crossover
