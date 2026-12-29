import QuantizeExtract

/-!
# Row operations in the Hilbert-space stationary algebra
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Quantized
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open Quantize (Pairs Table)
variable {o : Fin m}

open Multiples (Packet Represents merge merge_rel reorder representation)

variable {R₀ : E →L[ℂ] E →L[ℂ] E}

open Quantize (pull keep two)
variable {t₀ : Fin n} {U : Fin n → Fin m → ℂ}
variable {V : Fin m → E} {Y₀ : Fin n → E}

def pairings (V : Fin m → E) : Grid m := fun i j => ⟪V j,V i⟫_ℂ

def realizes (R : E →L[ℂ] E →L[ℂ] E) (d : ℕ) (o : Fin m) (V : Fin m → E) :=
  Quantize.Fits o (Quantize.rate d (pairings V)) (Quantize.rate d (pairings V))
    (Quantize.rate d (mulTable R V V))

lemma inner_sum_pair (X : ι → E) (u v : ι → ℂ) :
    ⟪∑ i, v i • X i,∑ i, u i • X i⟫_ℂ =
      FourStrip.contract u v (fun i j => ⟪X j,X i⟫_ℂ) := by
  rw [inner_sum]
  simp only [FourStrip.contract,sum_inner,inner_smul_left,inner_smul_right,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pull_pair (h : ∀ i, FourStrip.linear (U i) V = Y₀ i) :
    pull U (pairings V) = pairings Y₀ := by
  funext i j
  rw [pairings,← h,← h,inner_linear]
  rfl

lemma product_combination (R : E →L[ℂ] E →L[ℂ] E) (h : ∀ i, FourStrip.linear (U i) V = Y₀ i)
    (i : Pairs n) :
    R (Y₀ i.1) (Y₀ i.2) = ∑ j, two U i j • R (V j.1) (V j.2) := by
  rw [← h,← h,Fintype.sum_prod_type]
  unfold FourStrip.linear
  rw [map_sum R,_root_.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul R,_root_.smul_apply,map_sum,Finset.smul_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul,smul_smul];rfl

lemma pull_mul (R : E →L[ℂ] E →L[ℂ] E) (h : ∀ i, FourStrip.linear (U i) V = Y₀ i) :
    pull (two U) (mulTable R V V) = mulTable R Y₀ Y₀ := by
  funext i j
  rw [mulTable,product_combination R h j,product_combination R h i]
  exact (inner_sum_pair (fun k : Pairs m => R (V k.1) (V k.2)) (two U i) (two U j)).symm

lemma realizes.apply (a : realizes R₀ d o V) (b : keep U t₀ o)
    (h : ∀ i, FourStrip.linear (U i) V = Y₀ i) : realizes R₀ d t₀ Y₀ := by
  have k := Quantize.Fits.compress a b
  rwa [Quantize.pull_rate,Quantize.pull_rate,pull_pair h,pull_mul _ h] at k

#print axioms inner_sum_pair
#print axioms pull_pair
#print axioms product_combination
#print axioms pull_mul
#print axioms realizes.apply

end YMCS.Marked.InfiniteBox.Quantized
