import FusionStep

/-!
# The thermal error pays for the cost of repeated enlargement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Five.Exterior.LimitRank
open BoxControl (small)
variable {μ z : ℝ} {E : ℕ → ℝ}

def increment (J : ℝ) (d : ℕ) (μ : ℝ) (n : ℕ) :=
  (1+J+J^2)*√(16*small d μ n)

lemma decay_factor (v : 0 < μ) :
    Tendsto (fun n : ℕ => √(exp (-μ*((n:ℝ)/2)))) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).sqrt
  rw [sqrt_zero] at t
  exact t.congr fun n => by rw [← exp_nat_mul]; congr 2; ring

lemma increment_double (J μ : ℝ) (d n : ℕ) :
    increment J d μ (2*n) = increment J d μ n * √(exp (-μ*((n:ℝ)/2))) := by
  have c := pref_pos d
  have i : 0 ≤ 16 * small d μ n := by unfold small; positivity
  unfold increment
  rw [mul_assoc,← sqrt_mul i]
  unfold small
  push_cast
  rw [mul_assoc (16:ℝ) (pref _ * _),mul_assoc,← exp_add]
  ring_nf

structure Control (l : ℕ) (K : ℝ) (E : ℕ → ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  rate : 1 ≤ K
  stage : ∀ m ≥ n, 0 ≤ E m ∧ K*E (2*m) ≤ E m/2 ∧ Doubles l m K (E m)

lemma Control.next (c : Control l K E n) : Control l K E (2*n) :=
  ⟨by have := c.pos;omega,c.rate,fun _ h => c.stage _ (by omega)⟩

theorem controls (s : Scalar l r) :
    ∃ K E, ∀ᶠ n in atTop, Control l K E n := by
  obtain ⟨J,i,t⟩ := affordable s
  obtain ⟨Z,z,d,μ,f,o,_,v,a⟩ := s
  have p : 0 ≤ J := zero_le_one.trans i
  have g := (decay_factor v).const_mul (J^3)
  rw [mul_zero] at g
  obtain ⟨b,h⟩ := eventually_atTop.mp
    ((g.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (eventual_edge f o v a i t))
  refine ⟨J^3,increment J d μ,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop b] with n j c
  refine ⟨j,one_le_pow₀ i,fun m u => ?_⟩
  have e : 0 ≤ increment J d μ m := by unfold increment; positivity
  have y := h m (c.trans u)
  refine ⟨e,?_,y.2.three i⟩
  rw [increment_double,mul_left_comm,show increment J d μ m / 2 = increment J d μ m * (1/2) by ring]
  exact mul_le_mul_of_nonneg_left y.1.le e

#print axioms decay_factor
#print axioms increment_double
#print axioms Control.next
#print axioms controls

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
