import SectorRows

/-!
# Every visible sector in the cubic state has probability at least the inverse thermal rank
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
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

variable {χ ψ : Packet → ℂ} {S : Sectors A φ R₀ m} {i j : Fin m}
variable {V₀ : Fin m → E}

theorem price_floor (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z d (pref d) μ)
    (b : 0 < d) (v : 0 < μ) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : invariant A a₀) (o : a₀ ≠ 0) (q : R₀ b₀ a₀ = a₀) :
    1 ≤ (d:ℝ)*‖b₀‖^2 := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  obtain ⟨n,i,W,u,y⟩ := rows p g a₀ h
  have t := full_test f a b v g e b₀ W (fun _ => u)
  rw [massRead,row_read y,row_plain y,row_value] at t
  have w : ⟪a₀,ContinuousLinearMap.adjoint (R₀ b₀) a₀⟫_ℂ = ((‖a₀‖^2:ℝ):ℂ) := by
    rw [adjoint_inner_right,q,inner_self_eq_norm_sq_to_K];simp
  simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,zero_mul,sub_zero] at t
  have j := norm_pos_iff.mpr o
  apply (mul_le_mul_iff_left₀ (show 0 < ((n:ℝ)*‖a₀‖^2)^2 by positivity)).mp
  rw [one_mul]
  exact t.trans_eq (by ring)

theorem Sectors.floor (S : Sectors A φ R₀ m) (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (b : 0 < d) (v : 0 < μ)
    (g : Theory l A φ) (e : Represents A φ R₀) (i : Fin m) :
    1/(d:ℝ) ≤ S.weight i := by
  have p : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  rw [div_le_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm]
  exact price_floor f a b v g e (S.joint i).1 (S.live i) (S.own p g e i)

theorem Sectors.ceiling (S : Sectors A φ R₀ m) (p : Scalar l r) (g : Theory l A φ)
    (e : Represents A φ R₀) (i : Fin m) : 1/(r:ℝ) ≤ S.weight i := by
  obtain ⟨_,_,_,_,f,b,w,v,a⟩ := p
  exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr b) (Nat.cast_le.mpr w)).trans
    (S.floor f a b v g e i)

#print axioms price_floor
#print axioms Sectors.floor
#print axioms Sectors.ceiling

end YMCS.Marked.InfiniteBox.Multiples
