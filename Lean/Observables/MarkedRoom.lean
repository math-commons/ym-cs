import MarkedSignedStrip

/-!
# A diverging short anchor negligible relative to any target time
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

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

def Space (φ : Filter α) (L U T : α → ℕ) :=
  Fits φ L U T ∧ Tendsto (fun i => (↑(2*L i:ℕ):ℝ)/T i) φ (𝓝 0)

def rest (L T : α → ℕ) (i : α) := T i - 2*L i

lemma Fits.above (b : Fits φ L U T) : ∀ᶠ i in φ, 2*L i ≤ T i :=
  b.choose_spec.mono fun _ a => a.1

lemma Space.rest_ratio (a : Space φ L U T) (b : Fits φ L U T') (e : Ratio φ T T' z) :
    Ratio φ T (rest L T') z := by
  have u := e.2.sub a.2
  rw [sub_zero] at u
  refine ⟨e.1,u.congr' ?_⟩
  filter_upwards [b.above] with i v
  rw [rest,Nat.cast_sub v,sub_div]

lemma Space.late (b : Space φ L U T) (x : ∀ᶠ i in φ, 0 < L i) :
    ∀ᶠ i in φ, L i ≤ rest L T i := by
  filter_upwards [x,b.1.above,b.2.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with i p q a
  have t : (0:ℝ) < T i := by exact_mod_cast (show 0 < T i by omega)
  rw [div_lt_div_iff₀ t (by norm_num),one_mul] at a
  have h : (2*L i)*2 < T i := by exact_mod_cast a
  unfold rest
  omega

lemma anchor (w : Clover.Window φ G L U ρ) : Fits φ L U (fun i => 2*L i) :=
  ⟨2,w.sides.mono fun _ q => ⟨le_rfl,Nat.mul_le_mul_left _ ((q 0).1.trans (q 0).2)⟩⟩

lemma floor_positive (w : Clover.Window φ G L U ρ) : ∀ᶠ i in φ, 0 < L i := by
  filter_upwards [w.lower.eventually (eventually_gt_atTop 0)] with i p
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at p

#print axioms Fits.above
#print axioms Space.rest_ratio
#print axioms Space.late
#print axioms anchor
#print axioms floor_positive

end YMCS.Five.Exterior.Counts.Crossover
