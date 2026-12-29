import MultipleProjection

/-!
# Regrouping a reflected product into separated reflected pairs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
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
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}

lemma join_short (i : Short c x) (j : Short c y) {L : ℝ}
    (a : FourStrip.Rel q.data (Space.joined x.data y.data (axis 0 L))) : Short c q := by
  have e (k) : (Space.joined x.data y.data (axis 0 L)).pos k 2 < (c:ℝ)/3 := by
    induction k using Fin.addCases with
    | left k =>
      simpa only [Space.joined,Fin.append_left,shift,axis,show (2:Axis) ≠ 0 by decide,
        ↓reduceIte,add_zero] using! i k
    | right k => simpa only [Space.joined,Fin.append_right] using! j k
  obtain ⟨f,_,h⟩ := a
  intro k
  rw [h]
  exact e _

lemma pair_join (k : 0 < c) (i : Short c x') (j : Short c y') {L : ℝ}
    (a : FourStrip.Rel q.data (Space.joined x.data y.data (axis 0 L)))
    (b : FourStrip.Rel z'.data (Space.joined x'.data y'.data (axis 0 L))) :
    FourStrip.Rel (panel k q (join_short i j b) 0).data
      (Space.joined (panel k x i 0).data (panel k y j 0).data (axis 0 L)) := by
  have t := spatial_cut (t:=0) a b
  simp only [move_zero] at t
  simp only [panel,NNReal.coe_zero,move_zero]
  have m := t.slide (clock ((c:ℝ)/3))
  have eq {n r : ℕ} (P : Plan n) (D : Plan r) (t : ℝ) :
      shift (Space.joined P D (axis 0 L)) (clock t) =
        Space.joined (move P t) (move D t) (axis 0 L) := by
    change move (stack (shift P (axis 0 L)) D) t = _
    rw [stack_move]
    have h : move (shift P (axis 0 L)) t = shift (move P t) (axis 0 L) := by
      unfold move shift; congr 1; funext j k; ring
    rw [h];rfl
  rw [eq] at m
  exact m

omit [CompleteSpace E] in
lemma op_scale (R : E →L[ℂ] E →L[ℂ] E) (a : ℂ) (x y : E) :
    R (a • x) y = a • R x y := by rw [map_smul];rfl

omit [CompleteSpace E] in
lemma op_plus (R : E →L[ℂ] E →L[ℂ] E) (x y z : E) :
    R (x+y) z = R x z + R y z := by rw [map_add];rfl

lemma profile_limit (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (x y x' y' : StateWord) :
    Tendsto (fun L => profile A φ (merge x y L) (merge x' y' L)) atTop
      (𝓝 (R₀ (profile A φ x x') (profile A φ y y'))) := by
  obtain ⟨c,k,i,j⟩ := common x' y'
  let X := panel k x i 0
  let Y := panel k y j 0
  have h := product p g e (.atom X) (.atom Y)
  rw [profile_band g k x i,profile_band g k y j,FourStrip.band,FourStrip.band,
    op_scale,map_smul,smul_smul]
  apply (h.const_smul (InfiniteBox.sign x'.data * InfiniteBox.sign y'.data)).congr'
  filter_upwards [merge_rel x y,merge_rel x' y',merge_rel X Y] with L a b d
  rw [profile_band g k _ (join_short i j b),FourStrip.band,b.sign_eq]
  have u := reorder g (x:=panel k _ (join_short i j b) 0) (y:=merge X Y L)
    ((pair_join k i j a b).trans d.symm)
  rw [u]
  exact congrArg (· • vacuumPart A (φ (merge X Y L))) (sign_stack x'.data y'.data).symm

#print axioms join_short
#print axioms pair_join
#print axioms op_scale
#print axioms op_plus
#print axioms profile_limit

end YMCS.Marked.InfiniteBox.Multiples
