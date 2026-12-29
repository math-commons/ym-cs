import QuantizedProduct

/-!
# Full product data at fixed positive width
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
variable [CompleteSpace E]
variable {R₀ : E →L[ℂ] E →L[ℂ] E}

theorem separated (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (p : Theory l A φ) (e : Represents A φ R₀)
    (h : ∀ i, Short (third c) (W i)) (g : ∀ i, Short (third c) (Z i))
    (x : W o = empty) (y : Z o = empty) :
    Quantize.Fits o (Quantize.rate d (FourStrip.front l W)) (Quantize.rate d (FourStrip.back l (third c) Z))
      (Quantize.rate d (mulTable R₀ (rows A φ W) (rows A φ Z))) := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  refine Quantize.Fits.pass (L:=atTop (α:=ℝ))
    (P':=fun _ => FourStrip.front l W) (Q':=fun _ => FourStrip.back l (third c) Z)
    (D':=fun L => middle A φ g (FourStrip.copies W L))
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
    (mul_limit s p e g W) (.of_forall fun L => ?_)
  have j := plane_data f a b v p (short_copies h L) g
    (o:=o) (no_points _ (by unfold FourStrip.copies;rw [x];rfl)) y
  rwa [(ends_same l h L).1] at j

def shiftedEnd (W : Fin m → StateWord) (n : ℕ) (i : Fin m) :=
  advance (W i) ((n:ℝ≥0)+1/3)

lemma short_both (W : Fin m → StateWord) :
    ∀ᶠ n in atTop, (∀ i, Short (third (2*n)) (FourStrip.centered W n i)) ∧
      (∀ i, Short (third (2*n)) (shiftedEnd W n i)) := by
  filter_upwards [centered_short W] with n h
  have k (i j) : (W i).data.pos j 2 + (n:ℝ) < 6*n/3 := by
    simpa [FourStrip.centered,advance,shift,move,clock] using h i j
  constructor
  · intro i j
    simp [FourStrip.centered,advance,shift,move,clock,third]
    linarith only [k i j]
  intro i j
  simp [shiftedEnd,advance,shift,move,clock,third]
  linarith only [k i j]

lemma shifted_back (l : ℕ) (W : Fin m → StateWord) (n : ℕ) :
    FourStrip.back l (third (2*n)) (shiftedEnd W n) = FourStrip.back l (6*n) (FourStrip.centered W n) := by
  funext i j
  simp only [FourStrip.back,shiftedEnd,FourStrip.centered,advance,move_add,third]
  push_cast
  rw [show (n:ℝ)+1/3 + -((3*(2*n)+1)/3) = n + -(6*n/3) by ring]

#print axioms separated
#print axioms short_both
#print axioms shifted_back

end YMCS.Marked.InfiniteBox.Quantized
