import MarkedKernel

/-!
# Represent a bounded reading on a possibly dependent family of vectors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem dual_reading (A : D → E) (g : D → ℂ) (k : 0 ≤ K)
    (h : ∀ x : D →₀ ℂ, ‖Finsupp.linearCombination ℂ g x‖ ≤
      K*‖Finsupp.linearCombination ℂ A x‖) :
    ∃ y : E, ‖y‖ ≤ K ∧ ∀ i, ⟪y,A i⟫_ℂ = g i := by
  let B := Finsupp.linearCombination ℂ A
  let U := Finsupp.linearCombination ℂ g
  let V := LinearMap.range B
  have v : Function.Surjective B.rangeRestrict := by
    rintro ⟨x,a,rfl⟩
    exact ⟨a,rfl⟩
  obtain ⟨S,e⟩ := LinearMap.exists_rightInverse_of_surjective B.rangeRestrict
    (LinearMap.range_eq_top.mpr v)
  have i (x : V) : B (S x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun e x)
  let G := U.comp S
  have u (x : V) : ‖G x‖ ≤ K * ‖x‖ :=
    (h (S x)).trans_eq (congrArg (K * ·) (congrArg norm (i x)))
  let F : V →L[ℂ] ℂ := G.mkContinuous K u
  have p : ‖F‖ ≤ K := F.opNorm_le_bound k u
  obtain ⟨T,j,m⟩ := exists_extension_norm_eq V F
  obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective T
  rw [LinearIsometryEquiv.norm_map] at m
  refine ⟨y,m.trans_le p,?_⟩
  have l (x : D →₀ ℂ) : ⟪y,B x⟫_ℂ = U x := by
    refine (j (B.rangeRestrict x)).trans ?_
    change U (S (B.rangeRestrict x)) = U x
    have b := h (S (B.rangeRestrict x)-x)
    change ‖U _‖ ≤ K*‖B _‖ at b
    rw [map_sub,map_sub,i,show (B.rangeRestrict x).val = B x from rfl,sub_self,norm_zero,mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  intro a
  simpa only [B,U,Finsupp.linearCombination_single,one_smul] using l (Finsupp.single a 1)

#print axioms dual_reading

end YMCS.Marked.InfiniteBox.Cylinder
