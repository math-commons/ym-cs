import VolumePlane

/-!
# The physical volume estimate measured at the true shortest side
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

lemma reference_side (n : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∃ j : ℕ, n ≤ j ∧ length j < M ∧ M-2 ≤ length j ∧ M ≤ 2*length j := by
  filter_upwards [eventually_ge_atTop (4+(n:ℝ))] with M h
  let k := ⌊3*M/2⌋₊
  have p : 0 ≤ 3*M/2 := by linarith
  have a : (k:ℝ) ≤ 3*M/2 := Nat.floor_le p
  have b : 3*M/2 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have e : (n:ℝ)+1 ≤ k := by linarith
  have i : n+1 ≤ k := by exact_mod_cast e
  refine ⟨k-1,by omega,?_⟩
  unfold BoxControl.length
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  constructor
  · linarith
  constructor <;> linarith

lemma volume_round (p : 0 < M) (b : ∀ i, M ≤ L i) (a : M ≤ 2*length n) :
    relativeVolume L (length n) ≤ 8*relativeVolume L M := by
  have t := p.trans_le (b 2)
  have x₁ := p.trans_le (b 0)
  have y₁ := p.trans_le (b 1)
  have q : 0 < length n := by linarith
  unfold relativeVolume Variation.factor
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    show 8*(L 2*L 0*L 1)*length n^3 = (L 2*L 0*L 1)*(2*length n)^3 by ring]
  gcongr

lemma rate_round (v : 0 < μ) (a : M-2 ≤ length n) :
    exp (-(μ/3))^n ≤ exp μ * exp (-(μ/2)*M) := by
  unfold BoxControl.length at a
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left a v.le]

def VolumeEstimate (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Function.Injective P.pos →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ L : Period, (∀ i, M ≤ L i) →
      dist (physical l P L) (plane l P) ≤ C * relativeVolume L M * exp (-(μ/2)*M)

theorem volume_estimate (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) : VolumeEstimate l μ := by
  intro m P h
  obtain ⟨C,p,q⟩ := plane_volume f g j v h
  obtain ⟨n,u⟩ := eventually_atTop.1 q
  refine ⟨C*8*exp μ,by positivity,?_⟩
  filter_upwards [reference_side n,eventually_gt_atTop 0] with M a e L b
  obtain ⟨k,w,r,t,y⟩ := a
  have z₁ := volume_round e b y
  have i := relative_ge e b
  refine (u k w L (fun i => r.trans_le (b i))).trans ?_
  calc
    _ ≤ C * (8*relativeVolume L M) * (exp μ * exp (-(μ/2)*M)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left z₁ p) (rate_round v t) (by positivity)
        (by have : 0 ≤ relativeVolume L M := zero_le_one.trans i;positivity)
    _ = _ := by ring

#print axioms reference_side
#print axioms volume_round
#print axioms rate_round
#print axioms volume_estimate

end YMCS.Marked.InfiniteBox
