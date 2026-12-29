import MultiplePair

/-!
# The inner product of two distant products with independent words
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

lemma common (x y : StateWord) : ∃ c, 0 < c ∧ Short c x ∧ Short c y :=
  ((eventually_gt_atTop 0).and ((height x).and (height y))).exists

omit [CompleteSpace E] in
lemma site_read (g : Theory l A φ) (k : 0 < c) (a : Short c x') (b : Short c y) {L : ℝ}
    (h : FourStrip.Rel q.data (Space.joined x.data y.data (axis 0 L)))
    (e : FourStrip.Rel z'.data (Space.joined x'.data y'.data (axis 0 L))) :
    ⟪φ z',φ q⟫_ℂ =
    (InfiniteBox.sign x'.data * InfiniteBox.sign y.data) *
      (InfiniteBox.sign (panel k y' b 0).data *
      Space.corr l (panel k x a 0).data (Space.reflect (panel k y' b 0).data)
        (FourStrip.offset L 0 ((c:ℝ)/3))) := by
  have j := spatial_cut (t:=0) h e
  simp only [move_zero] at j
  rw [g.products.inner,kernel,InfiniteBox.gram,e.sign_eq,show
    InfiniteBox.sign (Space.joined x'.data y'.data (axis 0 L)) =
      InfiniteBox.sign x'.data * InfiniteBox.sign y'.data from sign_stack x'.data y'.data,
    j.view (pair_inj q.upper z'.upper) l,sign_panel]
  have v := sideways (P:=x.data) (D:=x'.data) (Q:=y.data) (R:=y'.data) l L 0 0 ((c:ℝ)/3)
  simp only [zero_add,move_zero] at v
  have u := v (j.valid (pair_inj q.upper z'.upper))
  have t : InfiniteBox.sign x'.data * InfiniteBox.sign y.data *
      (InfiniteBox.sign y'.data * InfiniteBox.sign y.data) =
      InfiniteBox.sign x'.data * InfiniteBox.sign y'.data := by
    rw [mul_mul_mul_comm,sign_sq,mul_one]
  rw [← mul_assoc,t]
  simp only [panel,NNReal.coe_zero,move_zero]
  exact congrArg _ u

theorem merge_limit (p : Scalar l r) (g : Theory l A φ) (x y x' y' : StateWord) :
    Tendsto (fun L => ⟪φ (merge x' y' L),φ (merge x y L)⟫_ℂ) atTop
      (𝓝 ⟪profile A φ y' y,profile A φ x x'⟫_ℂ) := by
  obtain ⟨c,i,a,b⟩ := common x' y
  rw [profile_band g i y' b,profile_band g i x a,band_pair]
  have d : Tendsto (fun L => FourStrip.offset L 0 ((c:ℝ)/3) 0) atTop atTop := by
    simp only [FourStrip.offset,Pi.add_apply,axis,clock,show (0:Axis) ≠ 2 by decide,↓reduceIte,add_zero]
    exact tendsto_id
  apply ((signed_offset p g _ _ _ d).const_mul _).congr'
  filter_upwards [merge_rel x y,merge_rel x' y'] with L h w
  exact (site_read g i a b h w).symm

#print axioms common
#print axioms site_read
#print axioms merge_limit

end YMCS.Marked.InfiniteBox.Multiples
