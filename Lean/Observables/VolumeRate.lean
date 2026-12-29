import VolumeRectangle

/-!
# An explicit linear volume factor and half the scalar exponential rate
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

def volumeConstant (H : ℝ) (d : ℕ) := 3*√((H+H^2)*(32*16^3*4*pref d))

lemma edge_cost_eq (d n : ℕ) (μ : ℝ) (p : 0 ≤ H) (q : 0 ≤ V₁) :
    3*edgeCost (H+H^2) d μ (length n) (2*V₁) =
      volumeConstant H d * V₁ * exp (-(μ/3))^n := by
  have t := LimitRank.pref_pos d
  have r : exp (-μ * length n) = (exp (-(μ/3))^n)^2 := by
    rw [← exp_nat_mul,← exp_nat_mul]
    unfold BoxControl.length
    congr 1
    push_cast
    ring
  unfold edgeCost Variation.deviation volumeConstant
  rw [r, show (H+H^2)*(32*(16^3*(2*V₁)^2*(pref d*(exp (-(μ/3))^n)^2))) =
    ((H+H^2)*(32*16^3*4*pref d))*(V₁*exp (-(μ/3))^n)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  ring

lemma relative_ge (p : 0 < M) (q : ∀ i, M ≤ L i) : 1 ≤ relativeVolume L M := by
  unfold relativeVolume Variation.factor
  rw [one_le_div (by positivity),pow_succ,sq]
  have a := p.trans_le (q 2)
  have b := p.trans_le (q 0)
  gcongr <;> exact q _

lemma next_box (p : 0 < n) :
    (∀ i, length n < periods (n+1) (n+1) (n+1) i) ∧
    relativeVolume (periods (n+1) (n+1) (n+1)) (length n) ≤ 8 := by
  rw [Corner.Clover.cube_side]
  have a : (1:ℝ) ≤ n := by exact_mod_cast p
  have y : length (n+1) ≤ 2*length n := by
    unfold BoxControl.length
    push_cast
    linarith
  constructor
  · intro i
    unfold BoxControl.length
    push_cast
    linarith
  have i := BoxControl.positive p
  have j := BoxControl.positive (Nat.succ_pos n)
  unfold relativeVolume Variation.factor
  rw [div_le_iff₀ (by positivity),show 8*length n^3 =
    2*length n * (2*length n) * (2*length n) by ring]
  gcongr

def CompareVolume (l : ℕ) (P : Plan m) (μ C : ℝ) :=
  ∀ᶠ n in atTop, ∀ L : Period, (∀ i, length n < L i) →
    dist (physical l P L) (view l P n n n) ≤
      C * relativeVolume L (length n) * exp (-(μ/3))^n

lemma compare_volume (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) (h : Valid P) :
    ∃ C : ℝ, 0 ≤ C ∧ CompareVolume l P μ C := by
  have s : Scalar l d := ⟨Z₀,z,d,μ,f,j,le_rfl,v,g⟩
  obtain ⟨H,M,p,cap⟩ := uniform_caps s h
  refine ⟨volumeConstant H d,by unfold volumeConstant;positivity,?_⟩
  filter_upwards [tickets f g,h.rooms,Cylinder.length_top.eventually
    (eventually_ge_atTop M)] with n k o e L b
  rw [← edge_cost_eq d n μ p (zero_le_one.trans
    (relative_ge (BoxControl.positive o.1) (fun i => (b i).le)))]
  exact k.rectangle j f o h cap p e b le_rfl

#print axioms edge_cost_eq
#print axioms relative_ge
#print axioms next_box
#print axioms compare_volume

end YMCS.Marked.InfiniteBox
