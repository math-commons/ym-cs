import CrossoverStep

/-!
# A single finite Laplace sum describes all proportional changes of shape and volume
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

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

lemma Tracks.base (b : Tracks φ G l T X Y A)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits φ L U T) (x : Fits φ L U X) (y : Fits φ L U Y) :
    Tendsto (fun i => sheet l (G i) (T i) (X i) (Y i)) φ (𝓝 (curve A 1)) := by
  simpa only [one_mul,← curve_heat,Nat.cast_one] using b.line w p t x y one_pos

theorem Tracks.law (b : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (t' : Fits (↑V) L U T') (x' : Fits (↑V) L U X') (y' : Fits (↑V) L U Y')
    (u : Ratio (↑V) T T' f) (v : Ratio (↑V) X X' g) (z : Ratio (↑V) Y Y' h) :
    Tendsto (fun i => sheet l (G i) (T' i) (X' i) (Y' i)) (↑V)
      (𝓝 (curve A (f*g*h))) := by
  obtain ⟨B,r,e⟩ := b.step w p t x y t' u
  obtain ⟨C,s,a⟩ := r.step w p x y t' x' v
  obtain ⟨D,i,c⟩ := s.step w p y t' x' y' z
  have j := i.base w p t' x' y'
  rwa [c,a,e,mul_one,← mul_assoc] at j

theorem equal_volume (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits φ L U T) (x : Fits φ L U X) (y : Fits φ L U Y)
    (t' : Fits φ L U T') (x' : Fits φ L U X') (y' : Fits φ L U Y')
    (u : Ratio φ T T' f) (v : Ratio φ X X' g) (z : Ratio φ Y Y' h) (e : f*g*h = 1) :
    Tendsto (fun i => sheet l (G i) (T' i) (X' i) (Y' i) -
      sheet l (G i) (T i) (X i) (Y i)) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V a
  have b {T} (r : Fits φ L U T) : Fits (↑V) L U T := ⟨_,r.choose_spec.filter_mono a⟩
  have c {T T' f} (r : Ratio φ T T' f) : Ratio (↑V) T T' f := ⟨r.1,r.2.mono_left a⟩
  obtain ⟨A,_,j⟩ := extract (w.refine a) p (b t) X Y
  have r := j.law (w.refine a) p (b t) (b x) (b y) (b t') (b x') (b y') (c u) (c v) (c z)
  rw [e] at r
  simpa only [sub_self] using r.sub (j.base (w.refine a) p (b t) (b x) (b y))

#print axioms Tracks.base
#print axioms Tracks.law
#print axioms equal_volume

end YMCS.Five.Exterior.Counts.Crossover
