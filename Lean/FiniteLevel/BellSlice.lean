import BellReach
/-!
# Uniform comparison over a moving set of couplings
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def region (k : ℤ) (D w β : ℝ) :=
  goodSet (alternative β unitShape) k β D w

def tests (k : ℤ) (D w : ℝ) : Filter (ℝ × ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | p.2 ∈ region k D w p.1}

def coupling (i : ℝ × ℝ) := i.1 * i.2

lemma from_tests {P : ℝ × ℝ → Prop} (h : ∀ᶠ i in tests k D w, P i) :
    ∀ᶠ β in atTop, ∀ r ∈ region k D w β, P (β,r) := by
  rw [tests,eventually_inf_principal,eventually_comap] at h
  filter_upwards [h] with β u r j
  exact u (β,r) rfl j

lemma base_diverges (k : ℤ) (D w : ℝ) : Tendsto Prod.fst (tests k D w) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma admissible (k : ℤ) (D w : ℝ) :
    ∀ᶠ i in tests k D w, i.2 ∈ region k D w i.1 := by
  rw [tests,eventually_inf_principal]
  exact Eventually.of_forall fun _ j => j

lemma going (k : ℤ) (D w : ℝ) : Tendsto coupling (tests k D w) atTop := by
  have f := base_diverges k D w
  refine tendsto_atTop_mono' _ ?_ f
  filter_upwards [f.eventually (eventually_ge_atTop 0),admissible k D w] with i a j
  exact le_mul_of_one_le_right a (good_subset _ _ _ _ _ j).1

theorem regions (k : ℤ) (p : Prices 1 D) (e : 0 < w) (l : L ∈ sizes) :
    Central (tests k D w) (fun i => alternative (coupling i) L) k coupling (knob k D w/3) :=
  simultaneous (r:=Prod.snd) (provide (base_diverges k D w) unit_live) p e (admissible k D w)
    (provide (going k D w) l)

lemma bill (k : ℤ) (D : ℝ) (e : 0 < w) :
    1/(knob k D w/3)^2 = 4608*price k D/w := by
  rw [div_pow,knob_sq k D e,tax]
  have a := price_pos k D
  field_simp
  ring

#print axioms from_tests
#print axioms base_diverges
#print axioms admissible
#print axioms going
#print axioms regions
#print axioms bill
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
