import FourStripBilinear

/-!
# Spatial separation of the crossed words at any fixed time delay
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.FourStrip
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

variable {z' y' : StateWord} {J K : ℝ → StateWord}
  {U : Period → E →L[ℂ] E} {s₀ t₀ : ℝ≥0}

variable [CompleteSpace E]

lemma signed_offset (p : Scalar l r) (g : Theory l A φ) (x y : StateWord)
    (γ : ℝ → Period) (w : Tendsto (fun i => γ i 0) atTop atTop) :
    Tendsto (fun i => sign y.data * Space.corr l x.data (Space.reflect y.data) (γ i)) atTop
      (𝓝 ⟪vacuumPart A (φ y),vacuumPart A (φ x)⟫_ℂ) := by
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨_,_,v,q⟩ := scalar_gap p
  obtain ⟨Z,b⟩ := common_tail p a g v (q g) x.upper.1 (reflect_inj y.upper.1)
  have j := ((b 0).limit (γ:=axis 0) v
    (by simp only [axial]; exact tendsto_id)).const_mul (sign y.data)
  have e := mixing p a g (escaping_axis (by decide : (0:Axis) ≠ 2)) (φ x) (φ y)
  rw [Doubling.vacuum_left] at e
  have u := tendsto_nhds_unique (j.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) (e.congr fun i => by
    rw [travel_entry a g,flat_axial (by decide : (0:Axis) ≠ 2)]
    rfl)
  rw [← u]
  exact ((b 0).limit (γ:=γ) v w).const_mul _

variable {u₁ u₂ : StateWord}

omit [CompleteSpace E] in
lemma spatial_read (g : Theory l A φ) (k : 0 < c) (a : Short c y) (b : Short c u₂)
    (h : Grouped J (advance x (depth c)) u₂) (w : Grouped K y (advance u₁ (depth c)))
    (t : ℝ≥0) (L : ℝ) :
    ⟪φ (K L),A.T t (φ (J L))⟫_ℂ =
    (sign y.data * sign u₂.data) * (sign (panel k u₁ b (depth c+t)).data *
      Space.corr l (panel k x a (depth c+t)).data
        (Space.reflect (panel k u₁ b (depth c+t)).data) (offset L t ((c:ℝ)/3))) := by
  have v := (spatial_cut (t:=t) (h L) (w L)).valid
    (pair_inj ((J L).upper.move_upper _ t.2) (K L).upper)
  rw [Grouped.read g h w,sign_panel]
  simp only [advance,move_add] at v ⊢
  rw [sideways l L (depth c) t ((c:ℝ)/3) v]
  have e : sign y.data * sign u₂.data * (sign u₁.data * sign u₂.data) =
      sign y.data * sign u₁.data := by
    rw [mul_mul_mul_comm,sign_sq,mul_one]
  rw [← mul_assoc,e]
  simp only [panel,depth,NNReal.coe_add]
  rfl

theorem separated (p : Scalar l r) (g : Theory l A φ) (k : 0 < c)
    (a : Short c y) (b : Short c u₂)
    (h : Grouped J (advance x (depth c)) u₂) (w : Grouped K y (advance u₁ (depth c)))
    (t : ℝ≥0) :
    Tendsto (fun L => ⟪φ (K L),A.T t (φ (J L))⟫_ℂ) atTop
      (𝓝 ⟪band A φ k u₁ b (depth c+t),band A φ k x a (depth c+t)⟫_ℂ) := by
  rw [band_pair]
  have d : Tendsto (fun L => offset L t ((c:ℝ)/3) 0) atTop atTop := by
    simp only [offset,Pi.add_apply,axis,clock,show (0:Axis) ≠ 2 by decide,↓reduceIte,add_zero]
    exact tendsto_id
  exact ((signed_offset p g _ _ _ d).const_mul _).congr fun L => (spatial_read g k a b h w t L).symm

#print axioms signed_offset
#print axioms spatial_read
#print axioms separated

end YMCS.Marked.InfiniteBox.FourStrip
