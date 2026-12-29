import MultipleJoin

/-!
# Stationary vectors of translated and reordered words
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

omit [CompleteSpace E] in
lemma test_ext (g : Theory l A φ) {u v : E}
    (h : ∀ w, ⟪φ w,u⟫_ℂ = ⟪φ w,v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ
  intro w
  refine closure_minimal (s:=(Submodule.span ℂ (Set.range φ) : Set E)) ?_ (isClosed_eq
    (show Continuous (fun x => ⟪x,u⟫_ℂ) from continuous_id.inner continuous_const)
    (show Continuous (fun x => ⟪x,v⟫_ℂ) from continuous_id.inner continuous_const)) (g.products.dense w)
  intro z k
  change ⟪z,u⟫_ℂ = ⟪z,v⟫_ℂ
  induction k using Submodule.span_induction with
  | mem x a => obtain ⟨w,rfl⟩ := a; exact h w
  | zero => simp
  | add x y _ _ i j => rw [_root_.inner_add_left,_root_.inner_add_left,i,j]
  | smul a x _ i => rw [inner_smul_left,inner_smul_left,i]

omit [CompleteSpace E] in
lemma reorder (g : Theory l A φ) (h : FourStrip.Rel x.data y.data) : φ x = φ y := by
  apply test_ext g
  intro w
  rw [g.products.inner,g.products.inner,kernel,kernel,InfiniteBox.gram,InfiniteBox.gram]
  exact congrArg (InfiniteBox.sign w.data * ·)
    ((h.add (FourStrip.Rel.refl (Space.reflect w.data))).view (pair_inj x.upper w.upper) l)

lemma raise (g : Theory l A φ) (x : StateWord) (t : ℝ≥0) :
    vacuumPart A (φ (advance x t)) = vacuumPart A (φ x) := by
  rw [← g.shifts.2,Inertia.proj_time]

lemma stationary_word (g : Theory l A φ) {u v : ℝ≥0}
    (h : FourStrip.Rel (move x.data u) (move y.data v)) :
    vacuumPart A (φ x) = vacuumPart A (φ y) := by
  rw [← raise g x u,← raise g y v,reorder g (x:=advance x u) (y:=advance y v) h]

omit [CompleteSpace E] in
lemma advance_join (g : Theory l A φ) {L : ℝ}
    (h : FourStrip.Rel x.data (Space.joined y.data z'.data (axis 0 L))) (t : ℝ≥0)
    (e : FourStrip.Rel q.data
      (Space.joined (advance y t).data (advance z' t).data (axis 0 L))) :
    A.T t (φ x) = φ q := by
  rw [g.shifts.2]
  apply reorder g
  apply FourStrip.Rel.trans _ e.symm
  have k := h.slide (clock t)
  have j : shift (Space.joined y.data z'.data (axis 0 L)) (clock t) =
      Space.joined (advance y t).data (advance z' t).data (axis 0 L) := by
    change move (stack (shift y.data (axis 0 L)) z'.data) t = _
    rw [stack_move]
    have m : move (shift y.data (axis 0 L)) t = shift (move y.data t) (axis 0 L) := by
      unfold move shift; congr 1; funext i a;ring
    rw [m]; rfl
  rw [j] at k
  exact k

#print axioms test_ext
#print axioms reorder
#print axioms raise
#print axioms stationary_word
#print axioms advance_join

end YMCS.Marked.InfiniteBox.Multiples
