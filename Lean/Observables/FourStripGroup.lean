import FourStripShuffle

/-!
# Families of arbitrary words in two clusters with a varying distance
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

def Grouped (J : ℝ → StateWord) (x y : StateWord) :=
  ∀ L, Rel (J L).data (Space.joined x.data y.data (axis 0 L))

lemma Rel.sign_eq (h : Rel P D) : sign P = sign D := by
  obtain ⟨f,p,_⟩ := h
  unfold InfiniteBox.sign
  simp_rw [p]
  exact Equiv.prod_comp f (fun j => parity 2 (D.labels j))

lemma sign_stack (P : Plan m) (D : Plan n) :
    sign (stack P D) = sign P * sign D := by
  simp [InfiniteBox.sign,stack,Fin.prod_univ_add]

lemma sign_real (P : Plan m) : conj (sign P) = sign P := by
  rw [InfiniteBox.sign,map_prod]
  refine prod_congr rfl fun j _ => ?_
  unfold parity
  split <;> simp

lemma sign_sq (P : Plan m) : sign P * sign P = 1 := by
  rw [InfiniteBox.sign,← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  unfold parity
  split <;> simp

lemma Grouped.sign (h : Grouped J x y) (L : ℝ) :
    InfiniteBox.sign (J L).data = InfiniteBox.sign x.data * InfiniteBox.sign y.data :=
  (h L).sign_eq.trans (sign_stack x.data y.data)

lemma Grouped.read (g : Theory l A φ) (h : Grouped J x y) (k : Grouped K z' y')
    (t : ℝ≥0) (L : ℝ) :
    ⟪φ (K L),A.T t (φ (J L))⟫_ℂ =
      (InfiniteBox.sign z'.data * InfiniteBox.sign y'.data) *
      Space.corr l (pair (move x.data t) z'.data) (pair (move y.data t) y'.data) (axis 0 L) := by
  rw [g.shifts.2,g.products.inner,kernel,InfiniteBox.gram,k.sign]
  exact congrArg (_ * ·) ((spatial_cut (t:=t) (h L) (k L)).view
    (pair_inj ((J L).upper.move_upper _ t.2) (K L).upper) l)

variable [CompleteSpace E]

lemma Grouped.bounded (p : Scalar l r) (g : Theory l A φ) (h : Grouped J x y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L in atTop, ‖φ (J L)‖ ≤ B := by
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨_,_,v,q⟩ := scalar_gap p
  obtain ⟨Z,w⟩ := common_tail p a g v (q g) (pair_inj x.upper x.upper) (pair_inj y.upper y.upper)
  have b := (w 0).limit (γ:=axis 0) v (by simp only [axial]; exact tendsto_id)
  let c := InfiniteBox.sign x.data * InfiniteBox.sign y.data
  have e := (Complex.continuous_re.tendsto _).comp (b.const_mul c)
  refine ⟨√((c*Z).re+1),sqrt_nonneg _,?_⟩
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _))] with L j
  apply le_sqrt_of_sq_le
  rw [← Crossing.self_real]
  have d := Grouped.read g h h 0 L
  rw [A.start,NNReal.coe_zero,move_zero,move_zero] at d
  rw [d]
  exact j.le

#print axioms Rel.sign_eq
#print axioms sign_stack
#print axioms sign_real
#print axioms sign_sq
#print axioms Grouped.sign
#print axioms Grouped.read
#print axioms Grouped.bounded

end YMCS.Marked.InfiniteBox.FourStrip
