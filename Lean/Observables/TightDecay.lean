import TightOctet

/-!
# Summably small doubling costs on all sufficiently large even scales
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


def excess (J μ : ℝ) (d n : ℕ) := 2*√(J^2 * (32 * small d μ n))

lemma excess_nn (J μ : ℝ) (d n : ℕ) : 0 ≤ excess J μ d n := by
  unfold excess
  positivity

lemma shrinks (v : 0 < μ) (J : ℝ) (d : ℕ) :
    Tendsto (excess J μ d) atTop (𝓝 0) := by
  have a := (decay_factor v).pow 2
  simp only [sq_sqrt (exp_pos _).le,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at a
  have t := (((((a.const_mul (pref d)).const_mul 32).const_mul (J^2)).sqrt).const_mul 2)
  unfold excess BoxControl.small
  simpa only [mul_zero,sqrt_zero] using t

lemma halving (J μ : ℝ) (d n : ℕ) :
    excess J μ d (2*n) = excess J μ d n * √(exp (-μ*((n:ℝ)/2))) := by
  have p := LimitRank.pref_pos d
  have q : 0 ≤ J^2 * (32 * small d μ n) := by unfold small; positivity
  unfold excess
  rw [mul_assoc,← sqrt_mul q]
  unfold small
  push_cast
  rw [mul_assoc (J^2),mul_assoc (32:ℝ),mul_assoc (pref _),← exp_add]
  ring_nf

lemma cheap_edge (f : Replicas.Profile l Z₀) (o : 0 < d) (v : 0 < μ)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (p : Affordable l J) :
    ∀ᶠ n in atTop, Edge l (2*n) (excess J μ d (2*n)) := by
  have b : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  filter_upwards [b.eventually p,b.eventually (BoxControl.cheap a v o),
    eventually_gt_atTop 0] with n k y i
  intro x u A B m P H g w
  have t : 0 < small d μ (2*n) := mul_pos (LimitRank.pref_pos _) (exp_pos _)
  have j := y x u (2*n) (3*n) A B ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  have m := BoxControl.price_limit f (by have := A.1; omega : 0 < x)
    (by have := B.1; omega : 0 < u) (by omega : 0 < 2*n) (by omega : 2*n ≤ 3*n)
  have c := m.abs.eventually (gt_mem_nhds (j.trans_lt
    (by linarith : 16*small d μ (2*n) < 32 * small d μ (2*n))))
  unfold BoxControl.band at A B
  have r := k x u (2*(2*n)) A.1 (by omega) B.1 (by omega) le_rfl (by omega)
  refine reflected g w (excess_nn ..) ?_
  filter_upwards [c,r] with W h z
  change |quoted l x u (2*n) (3*n) W| < _ at h
  unfold BoxControl.quoted at h
  rw [show 2*(3*n)-2*n=2*(2*n) by omega] at h
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul z h.le (abs_nonneg _) (sq_nonneg _))) zero_le_two

#print axioms excess_nn
#print axioms shrinks
#print axioms halving
#print axioms cheap_edge

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
