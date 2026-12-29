import SingleCut
import ElementarySequence

/-!
# One common refining square for the thermal and two-point tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

open InfiniteBox
open BoxControl (full unit)

def short (n : ℕ) (w : Mesh 1) :=
  Stress.patch w (unit w*(3*n)) (full w (3*n)) (full w (3*n))

lemma short_limit (o : 0 < n) :
    Tendsto (short n) BoxControl.fine (shapeFilter 1 n (2,2)) := by
  have p : 0 < 3*n := by omega
  have t := FiniteRead.short_time (3*n)
  have d := BoxControl.count_limit p
  rw [show Reading.unitSize (3*n) = n by unfold Reading.unitSize; push_cast;ring] at t
  rw [show BoxControl.length (3*n) = 2*n by unfold BoxControl.length;push_cast;ring] at d
  exact (Stress.patch_data (Q:=id) BoxControl.shrinks
    (by exact_mod_cast o : (0:ℝ)<n) (by positivity : (0:ℝ)<2*n) (by positivity : (0:ℝ)<2*n)
    t d d 0).1

/-- One diagonal difference or one mixed pair, with the exterior test on
the very same mesh. No growth law is imposed on the sequence of errors. -/
def Joint (l r : ℕ) :=
  ∃ j : Bool, ∀ ε > 0, ∀ ρ : ℝ, 0 < ρ → ∃ᶠ n in atTop, ∃ᶠ w in BoxControl.fine,
    rawExterior 1 l r (short n w) ≤ ε ∧ exp (-ρ)^n < Elementary.rawSignal l (3*n) j w

theorem Joint.scalar (o : 0 < r) (a : Joint l r) : ThermalBound.Scalar l r := by
  obtain ⟨j,h⟩ := a
  refine (single_iff o l one_pos).mp ?_
  intro η e
  obtain ⟨n,b,z⟩ := ((h _ e 1 one_pos).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨n,by exact_mod_cast z,(short_limit z).frequently
    (b.mono fun _ u => u.1)⟩

theorem joint_iff (o : 0 < r) (l : ℕ) :
    Joint l r ↔ ThermalBound.Scalar l r ∧ Survives l := by
  constructor
  · intro h
    have v := h.scalar o
    obtain ⟨j,b⟩ := h
    refine ⟨v,(Elementary.sequence_iff v).mpr ⟨j,fun ρ p => ?_⟩⟩
    exact (b 1 one_pos ρ p).mono fun _ k => k.mono fun _ i => i.2
  rintro ⟨v,m⟩
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨j,h⟩ := (Elementary.sequence_iff v).mp m
  have b := (AlongTime.Window.standard_iff a).mpr v
  refine ⟨j,fun ε e ρ p => ?_⟩
  have q := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (fine a one_pos one_pos e b)
  refine ((h ρ p).and_eventually (q.and (eventually_gt_atTop 0))).mono ?_
  rintro n ⟨u,d,t⟩
  exact (u.and_eventually ((short_limit t).eventually d)).mono fun _ f => ⟨le_of_lt f.2,f.1⟩

#print axioms short_limit
#print axioms Joint.scalar
#print axioms joint_iff

end YMCS.Five.Exterior.OneSquare
