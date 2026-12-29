import FusionValue

/-!
# Saturation from two local continuum correlations and an arbitrarily small slack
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

variable {z : ℂ} {B : ι → ℝ}

def cushion (x b a : ℝ) := a*(max 1 (x^8*b/a^8) + x)

lemma strict (p : 0 < H) (q : 0 < C) (b : ℝ) :
    0 < cushion H b C ∧ b < ((H/cushion H b C)⁻¹)^8 := by
  let t := max 1 (H^8*b/C^8)+H
  have i : 1 ≤ t := (le_max_left _ _).trans (le_add_of_nonneg_right p.le)
  have j := zero_lt_one.trans_le i
  have u : H^8*b/C^8 < t :=
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ p)
  have v : t ≤ t^8 := by simpa using pow_le_pow_right₀ i (by decide : 1 ≤ 8)
  refine ⟨mul_pos q j,?_⟩
  change b < ((H/(C*t))⁻¹)^8
  rw [inv_div,div_pow,lt_div_iff₀ (by positivity),mul_pow,mul_comm b,mul_comm (C^8)]
  exact (div_lt_iff₀ (by positivity)).mp (u.trans_le v)

structure Local (U : Filter ι) (l n : ℕ) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) : Prop where
  live : z ≠ 0
  small : Tendsto D U (𝓝 0)
  room : ∀ᶠ i in U, Valid (A i) ∧ Room (A i) n ∧ 0 < D i
  main : Tendsto (fun i => (D i:ℂ) * view l (A i) n n n) U (𝓝 z)
  copies : Tendsto (fun i => (D i)^8 * ‖octet l (A i) n‖) U (𝓝 (‖z‖^8))

def slack (l n : ℕ) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) (i : ι) :=
  cushion (D i) ‖octet l (A i) n‖ ‖z‖

lemma Local.limit (h : Local U l n A D z) :
    Tendsto (slack l n A D z) U (𝓝 ‖z‖) := by
  have p := norm_pos_iff.mpr h.live
  have q := h.copies.div_const (‖z‖^8)
  have g := (((tendsto_const_nhds (x:=(1:ℝ))).max q).add h.small).const_mul ‖z‖
  rw [div_self (by positivity : ‖z‖^8 ≠ 0),max_self,add_zero,mul_one] at g
  exact g

def normalizedScale (l n : ℕ) (A : ι → Plan m) (D : ι → ℝ) (z : ℂ) (i : ι) :=
  D i / slack l n A D z i

theorem Local.seed (h : Local U l n A D z) : Seed U l A n (normalizedScale l n A D z) := by
  have q := norm_pos_iff.mpr h.live
  constructor
  · filter_upwards [h.room] with i v
    obtain ⟨a,b,p⟩ := v
    have c := strict p q ‖octet l (A i) n‖
    exact ⟨a,b,div_pos p c.1,((octet_limit l a b).norm.eventually
      (gt_mem_nhds c.2)).mono fun _ e => e.le⟩
  refine (sharp_view (h.room.mono fun _ v => ⟨v.1,v.2.1⟩) _ _).mpr ?_
  have v := h.main.norm.div h.limit q.ne'
  rw [div_self q.ne'] at v
  apply v.congr'
  filter_upwards [h.room] with i e
  simp only [Pi.div_apply,normalizedScale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e.2.2]
  ring

#print axioms strict
#print axioms Local.limit
#print axioms Local.seed

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
