import ElementaryRepresentatives

/-!
# A stationary off-diagonal one-point vector has zero norm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}

lemma signed_self (g : Theory l A φ) (p : Label) (a : 0 < τ) :
    parity 2 p * plane l (upright p τ) =
      (‖φ (point p (clock τ) (by rwa [clock_two]))‖:ℂ)^2 := by
  let y := point p (clock τ) (by rwa [clock_two])
  have z : InfiniteBox.sign y.data = parity 2 p := by
    simp [y,point,InfiniteBox.sign,atom]
  rw [← z]
  change kernel l y y = _
  rw [← g.products.inner,inner_self_eq_norm_sq_to_K]
  rfl

lemma mixed_sign : parity 2 mixed = 1 := by
  unfold parity
  rw [if_pos (by decide)]

lemma diagonal_sign : parity 2 diagonal = 1 := by
  unfold parity
  rw [if_pos (by decide)]

lemma rotated_sign : parity 2 (backLabel mixed) = -1 := by
  unfold parity
  rw [if_neg (by decide)]

lemma line_continuous (p : Label) :
    Continuous (fun x => (horizontal p x 0 1).pos) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  induction i using Fin.addCases
  · simp only [horizontal,pair,Fin.append_left,atom]
    fin_cases j <;> simp [spot] <;> fun_prop
  simp only [horizontal,pair,Fin.append_right]
  exact continuous_const

lemma Still.odd (h : Still l mixed) (g : Theory l A φ) (s : Scalar l r) :
    φ (onePoint mixed) = 0 := by
  have a : Function.Injective (horizontal mixed 0 0 1).pos :=
    pair_inj (atom_upper mixed (u:=spot 0 1) one_pos) (atom_upper mixed (u:=spot 0 1) one_pos)
  have u := (plane_continuous s (horizontal mixed 0 0 1).labels a).tendsto.comp
    (((line_continuous mixed).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  have v : (plane l (horizontal mixed 0 0 1)).re ≤ 0 := by
    apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp u)
    filter_upwards [self_mem_nhdsWithin] with x e
    have q : 0 < x := e
    change (plane l (horizontal mixed x 0 1)).re ≤ 0
    rw [h.pivot g s q,sub_zero]
    have b := congrArg Complex.re (signed_self g (backLabel mixed) q)
    rw [rotated_sign,neg_one_mul,Complex.neg_re,← Complex.ofReal_pow,Complex.ofReal_re] at b
    exact neg_nonneg.mp (b.symm ▸ sq_nonneg _)
  have o : spot 0 1 = clock 1 := by funext j;fin_cases j <;> simp [spot,clock]
  have z : horizontal mixed 0 0 1 = upright mixed 1 := by unfold horizontal upright;rw [o]
  rw [z] at v
  have t := congrArg Complex.re (signed_self g mixed one_pos)
  rw [mixed_sign,one_mul,← Complex.ofReal_pow,Complex.ofReal_re] at t
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (t.ge.trans v) (sq_nonneg _)))

#print axioms signed_self
#print axioms mixed_sign
#print axioms diagonal_sign
#print axioms rotated_sign
#print axioms line_continuous
#print axioms Still.odd

end YMCS.Marked.InfiniteBox.Elementary
