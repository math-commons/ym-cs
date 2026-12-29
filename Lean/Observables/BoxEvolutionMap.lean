import BoxEvolutionSpan

/-!
# Extending the time maps from the generating words to the Hilbert completion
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}
variable [CompleteSpace E]

theorem extension (h : Realizes l φ) (z : Scalar l r) (t : ℝ≥0) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ 1 ∧ ∀ a, T (combine φ 0 a) = combine φ t a := by
  let B := combine φ 0
  let V := LinearMap.range B
  have d : DenseRange (V.subtypeL : V → E) := by
    have g : Dense (V : Set E) := by
      unfold V B
      rw [combine_zero,Finsupp.range_linearCombination]
      exact h.dense
    exact g.mono fun x e => ⟨⟨x,e⟩,rfl⟩
  have v : Function.Surjective B.rangeRestrict := by
    rintro ⟨x,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨S,e⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_eq_top.mpr v)
  have i (x : V) : B (S x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun e x)
  let G := (combine φ t).comp S
  have u (x : V) : ‖G x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (contraction h z (S x) t).trans_eq (congrArg norm (i x))
  let F : V →L[ℂ] E := G.mkContinuous 1 u
  have p : ‖F‖ ≤ 1 := F.opNorm_le_bound zero_le_one u
  refine ⟨F.extend V.subtypeL,?_,?_⟩
  · have q := F.opNorm_extend_le (N:=1) d (fun x => by simp)
    simpa using q.trans (by simpa using p : (↑(1:ℝ≥0):ℝ)*‖F‖ ≤ 1)
  intro a
  let x : V := B.rangeRestrict a
  change F.extend V.subtypeL (V.subtypeL x) = _
  rw [F.extend_eq d isometry_subtype_coe.isUniformInducing]
  change combine φ t (S x) = _
  have q := contraction h z (S x - a) t
  change _ ≤ ‖B _‖ at q
  rw [map_sub,map_sub,i,show x.val = B a from rfl,sub_self,norm_zero] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

def Acts (φ : StateWord → E) (T : ℝ≥0 → E →L[ℂ] E) :=
  (∀ t, ‖T t‖ ≤ 1) ∧ ∀ t x, T t (φ x) = φ (advance x t)

theorem maps (h : Realizes l φ) (z : Scalar l r) : ∃ T, Acts φ T := by
  choose T p u using extension h z
  refine ⟨T,p,fun t x => ?_⟩
  simpa only [combine,Finsupp.linearCombination_single,advance_zero,one_smul] using
    u t (Finsupp.single x 1)

#print axioms extension
#print axioms maps

end YMCS.Marked.InfiniteBox
