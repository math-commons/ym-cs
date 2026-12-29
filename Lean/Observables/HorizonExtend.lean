import HorizonMove

/-!
# Unitary translations on the completion of the word span
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Space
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
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

open Elementary
variable {f : ℕ → ℝ} {ν B : ℝ} {w₀ : StateWord} {j₀ : ℕ}

variable {X₁ X₂ : StateWord} {U : Period → E →L[ℂ] E} {w₁ w₂ : E}

open UniformSpace

def lifted (φ : StateWord → E) (u : Period) :=
  Finsupp.linearCombination ℂ (fun x => φ (travel x u))

lemma lifted_inner (h : Realizes l φ) (a b : Combinations) (u : Period) :
    ⟪lifted φ u a,lifted φ u b⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ φ a,Finsupp.linearCombination ℂ φ b⟫_ℂ := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add x c a _ _ ih =>
    rw [map_add,map_add,inner_add_left,inner_add_left,ih]
    congr 1
    clear ih
    induction b using Finsupp.induction with
    | zero => simp
    | single_add y d b _ _ j =>
      rw [map_add,map_add,inner_add_right,inner_add_right,j]
      congr 1
      simp only [lifted,Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,
        h.inner,travel_kernel]

lemma norm_lifted (h : Realizes l φ) (a : Combinations) (u : Period) :
    ‖lifted φ u a‖ = ‖Finsupp.linearCombination ℂ φ a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),lifted_inner h a a u]

theorem extension [CompleteSpace E] (h : Realizes l φ) (u₀ : Period) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ 1 ∧ ∀ a, T (Finsupp.linearCombination ℂ φ a) = lifted φ u₀ a := by
  let B := Finsupp.linearCombination ℂ φ
  let V := LinearMap.range B
  have d : DenseRange (V.subtypeL : V → E) := by
    have g : Dense (V : Set E) := by
      unfold V B
      rw [Finsupp.range_linearCombination]
      exact h.dense
    exact g.mono fun x e => ⟨⟨x,e⟩,rfl⟩
  have v : Function.Surjective B.rangeRestrict := by
    rintro ⟨x,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨S,e⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_eq_top.mpr v)
  have i (x : V) : B (S x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun e x)
  let G := (lifted φ u₀).comp S
  have u (x : V) : ‖G x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact ((norm_lifted h (S x) u₀).le).trans_eq (congrArg norm (i x))
  let F : V →L[ℂ] E := G.mkContinuous 1 u
  have p : ‖F‖ ≤ 1 := F.opNorm_le_bound zero_le_one u
  refine ⟨F.extend V.subtypeL,?_,?_⟩
  · have q := F.opNorm_extend_le (N:=1) d (fun x => by simp)
    simpa using q.trans (by simpa using p : (↑(1:ℝ≥0):ℝ)*‖F‖ ≤ 1)
  intro a
  let x : V := B.rangeRestrict a
  change F.extend V.subtypeL (V.subtypeL x) = _
  rw [F.extend_eq d isometry_subtype_coe.isUniformInducing]
  change lifted φ u₀ (S x) = _
  have q := (norm_lifted h (S x - a) u₀).le
  change _ ≤ ‖B _‖ at q
  rw [map_sub,map_sub,i,show x.val = B a from rfl,sub_self,norm_zero] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

def Action (φ : StateWord → E) (U : Period → E →L[ℂ] E) :=
  (∀ u, ‖U u‖ ≤ 1) ∧ ∀ u x, U u (φ x) = φ (travel x u)

theorem action [CompleteSpace E] (h : Realizes l φ) : ∃ U, Action φ U := by
  choose U p v using extension h
  refine ⟨U,p,fun u x => ?_⟩
  simpa only [lifted,Finsupp.linearCombination_single,one_smul] using v u (Finsupp.single x 1)

#print axioms lifted_inner
#print axioms norm_lifted
#print axioms extension
#print axioms action

end YMCS.Marked.InfiniteBox.Space
