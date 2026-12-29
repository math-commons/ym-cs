import CrossGain

/-!
# Reducing continuity to one field
An inequality for padded transfer matrices controls coincident spatial
projections by mixed pairs of translated slices. See `Gram.construction`
and `Gram.current_construction` for the two fixed-torus criteria.
-/

/-! ## HS -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]

theorem hs (X : Matrix I J ℂ) :
    (Xᴴ * X).trace.re = ∑ u, ‖X.vec u‖^2 := by
  rw [← star_vec_dotProduct_vec, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  change (star (X.vec u) * X.vec u).re = _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem cauchy (X Y : Matrix I J ℂ) :
    (Xᴴ * Y).trace.re ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  rw [hs, hs, ← star_vec_dotProduct_vec, dotProduct]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun z => ‖X.vec z‖) (fun z => ‖Y.vec z‖))
  have h := Complex.abs_re_le_norm (∑ i, star (X.vec i) * Y.vec i)
  have b := norm_sum_le univ (fun i => star (X.vec i) * Y.vec i)
  simp only [norm_mul, norm_star] at b
  exact sq_le_sq' (abs_le.mp (h.trans b)).1 (abs_le.mp (h.trans b)).2

def columns (M : ι → Matrix I I ℂ) : Matrix (I × I) ι ℂ :=
  Matrix.of fun z i => (M i).vec z

omit [Fintype ι] in
theorem gram_entry (M : ι → Matrix I I ℂ) (i j : ι) :
    ((columns M)ᴴ * columns M) i j = ((M i)ᴴ * M j).trace :=
  star_vec_dotProduct_vec _ _

theorem gram_sum (M : ι → Matrix I I ℂ) :
    let V := columns M
    ((V * Vᴴ)ᴴ * (V * Vᴴ)).trace.re = ∑ i, ∑ j, ‖((M i)ᴴ * M j).trace‖ ^ 2 := by
  intro V
  rw [conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ V, trace_mul_cycle, ← Matrix.mul_assoc, Matrix.mul_assoc (Vᴴ * V)]
  have h := hs (Vᴴ * V)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  simp [V, Matrix.vec, gram_entry]

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Tensor -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]

def kernel (S : Matrix I I ℂ) := (S * S)ᵀ ⊗ₖ (S * S)

theorem kernel_cost (S : Matrix I I ℂ) (h : Sᴴ = S) :
    ((kernel S)ᴴ * kernel S).trace.re ≤ ((S*S)*(S*S)).trace.re ^ 2 := by
  have e : (S * S)ᴴ = S * S := by rw [conjTranspose_mul, h]
  have t : ((S * S)ᵀ)ᴴ = (S * S)ᵀ := by
    convert congrArg Matrix.transpose e using 1
    rfl
  rw [kernel, conjTranspose_kronecker, t, e, ← mul_kronecker_mul, trace_kronecker,
    ← transpose_mul, trace_transpose, Complex.mul_re]
  nlinarith [sq_nonneg (((S*S)*(S*S)).trace.im)]

omit [Fintype ι] in
theorem diagonal (M : ι → Matrix I I ℂ) (S : Matrix I I ℂ) (h : Sᴴ = S) (i : ι) :
    ((columns M)ᴴ * (kernel S * columns M)) i i =
      ((S * M i * S)ᴴ * (S * M i * S)).trace := by
  change star (M i).vec ⬝ᵥ (kernel S *ᵥ (M i).vec) = _
  rw [kernel, kronecker_mulVec_vec, transpose_transpose, star_vec_dotProduct_vec,
    conjTranspose_mul, conjTranspose_mul, h, ← trace_mul_cycle ((M i)ᴴ * S) (S * M i * S) S]
  simp only [Matrix.mul_assoc]

theorem tensor (M : ι → Matrix I I ℂ) (S : Matrix I I ℂ) (h : Sᴴ = S) :
    (∑ i, ((S * M i * S)ᴴ * (S * M i * S)).trace.re)^2 ≤
      ((S*S)*(S*S)).trace.re ^ 2 * ∑ i, ∑ j, ‖((M i)ᴴ * M j).trace‖ ^ 2 := by
  have a := cauchy (columns M * (columns M)ᴴ) (kernel S)
  rw [gram_sum] at a
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,trace_mul_cycle',
    trace_mul_cycle', Matrix.trace, Complex.re_sum] at a
  simp only [diag_apply, diagonal M S h] at a
  rw [mul_comm]
  exact a.trans (mul_le_mul_of_nonneg_left (kernel_cost S h) (by positivity))

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Pad -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}

def pad (p : ℕ) (F : Input → ℂ) (U : Input) := F (later p U)
def air (p : ℕ) : Device := register (p-1) .empty
def sandwich (p : ℕ) (P : Device) := nextOp (nextOp (air p) P) (air p)

lemma airborne (k : ℤ) (q : 0 < p) : Code k p (fun _ => 1) (air p) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  simpa only [Mask.empty,Complex.ofReal_one,air,Nat.succ_sub_one] using
    (Code.base (k:=k) r .empty (fun _ _ _ => rfl))

lemma extend (q : 0 < p) (h : Code k m F P) :
    Code k (p+m+p) (pad p F) (sandwich p P) := by
  convert ((airborne k q).append h).append (airborne k q) using 1
  funext U
  simp only [thenRead,one_mul,mul_one,pad]
  rfl

lemma sand (A : Reader β k b u v) (q : 0 < p) (P : Device) :
    A.matAt (sandwich p P) = A.H.T^p * A.matAt P * A.H.T^p := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  simp only [Reader.matAt,sandwich,air,Nat.succ_sub_one,nextOp,register,
    A.exactRead.1.empty, Matrix.mul_assoc]

lemma raw (A : Reader β k b u v) (q : 0 < p) (P : ι → Device) :
    (∑ i, (((A.matAt (sandwich p (P i)))ᴴ) * A.matAt (sandwich p (P i))).trace.re)^2 ≤
      (Chart.signedSum β k.natAbs b (dim (4*p) u v))^2 *
        ∑ i, ∑ j, ‖((A.matAt (P i))ᴴ * A.matAt (P j)).trace‖^2 := by
  have a := tensor (fun i => A.matAt (P i)) (A.H.T^p) (A.H.positive.isHermitian.pow p)
  rw [← pow_add, ← pow_add, show p+p+(p+p)=4*p by omega,
    A.exactRead.2.1 _ (by omega), Complex.ofReal_re] at a
  simp only [sand A q]
  exact a

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Normalize -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}

lemma discount_diag (h : 0 ≤ β) (A : Reader β k b u v) (t m : ℕ) (P : Device) :
    let Z := Chart.signedSum β k.natAbs b
    Real.exp (resizeLog Z t (2*m) u v) * (A.mixedAt m P P).re =
      discount (Z (dim t u v)) t ^ (2*m) * ((A.matAt P)ᴴ * A.matAt P).trace.re := by
  dsimp only
  rw [disc_ratio (signed_pos h _ _ _),Reader.mixedAt,Reader.measureAt,orient_re,
    Complex.div_ofReal_re,mul_assoc,mul_div_cancel₀ _ (signed_pos h _ _ _).ne']

lemma discount_pair (h : 0 ≤ β) (A : Reader β k b u v) (t m : ℕ) (P Q : Device) :
    let Z := Chart.signedSum β k.natAbs b
    Real.exp (resizeLog Z t (2*m) u v) * ‖A.mixedAt m P Q‖ =
      discount (Z (dim t u v)) t ^ (2*m) * ‖((A.matAt Q)ᴴ * A.matAt P).trace‖ := by
  dsimp only
  rw [disc_ratio (signed_pos h _ _ _),Reader.mixedAt,Reader.measureAt,orient_norm,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (signed_pos h _ _ _).le,mul_assoc,
    mul_div_cancel₀ _ (signed_pos h _ _ _).ne']

theorem reader (h : 0 ≤ β) (A : Reader β k b u v) (t : ℕ) (q : 0 < p) (P : ι → Device) :
    let w := fun r => Real.exp (resizeLog (Chart.signedSum β k.natAbs b) t r u v)
    (w (2*(p+m+p)) * ∑ i, (A.mixedAt (p+m+p) (sandwich p (P i)) (sandwich p (P i))).re)^2 ≤
      (w (4*p) * w (2*m))^2 * ∑ i, ∑ j, ‖A.mixedAt m (P j) (P i)‖ ^ 2 := by
  dsimp only
  rw [mul_pow _ (Real.exp _) 2, mul_assoc]
  conv_lhs => simp only [Finset.mul_sum, discount_diag h]
  conv_rhs => rhs; simp only [Finset.mul_sum, ← mul_pow, discount_pair h]
  rw [disc_ratio (signed_pos h _ _ _)]
  simp only [mul_pow, ← Finset.mul_sum]
  rw [show 2*(p+m+p) = 4*p + 2*m by omega, pow_add, mul_pow]
  refine (mul_le_mul_of_nonneg_left (raw A q P) (by positivity)).trans_eq ?_
  ring

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Finite -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}

def pair (β : ℝ) (k : ℤ) (u v m : ℕ) (F G : Input → ℂ) :=
  innerRP β k (pullTest (dim (2*m) u v) F) (pullTest (dim (2*m) u v) G)

theorem finite (h : 0 ≤ β) (k : ℤ) (t u v : ℕ) (q : 0 < p) (F : ι → Input → ℂ)
    (e : ∀ i, ∃ P, Code k m (F i) P) :
    let w := weight β k t u v
    (w (2*(p+m+p)) * ∑ i, (pair β k u v (p+m+p) (pad p (F i)) (pad p (F i))).re)^2 ≤
      (w (4*p) * w (2*m))^2 * ∑ i, ∑ j, ‖pair β k u v m (F j) (F i)‖ ^ 2 := by
  choose P z using e
  let A := Match.choose h k u v
  have g := tendsto_finsetSum univ (fun i _ => Complex.continuous_re.continuousAt.tendsto.comp
    ((extend q (z i)).cross_limit (extend q (z i)) h A))
  have f := tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
    ((z j).cross_limit (z i) h A).norm.pow 2))
  have b := fun r => (penalty_limit h k t r u v).rexp
  exact le_of_tendsto_of_tendsto' (((b (2*(p+m+p))).mul g).pow 2)
    ((((b (4*p)).mul (b (2*m))).pow 2).mul f) (fun j => reader h (A j) t q P)

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Spread -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def noise {l : ℕ} (g : α → Fin l → Fin l → ℂ) (u : α) :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else ‖g u i j‖^2

lemma noise_limit {l : ℕ} {g : α → Fin l → Fin l → ℂ}
    (h : ∀ i j, i ≠ j → Tendsto (fun u => g u i j) H (𝓝 0)) :
    Tendsto (noise g) H (𝓝 0) := by
  have a (i j : Fin l) :
      Tendsto (fun u => if i = j then (0:ℝ) else ‖g u i j‖ ^ 2) H (𝓝 0) := by
    by_cases k : i = j
    · simp only [if_pos k]
      exact tendsto_const_nhds
    simpa only [if_neg k, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using (h i j k).norm.pow 2
  unfold noise
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ => a i j))

lemma total {l : ℕ} {g : α → Fin l → Fin l → ℂ} {C : ℝ} {u : α}
    (h : ∀ i, ‖g u i i‖ ≤ C) :
    ∑ i, ∑ j, ‖g u i j‖^2 ≤ l * C^2 + noise g u := by
  have q (i j : Fin l) :
      ‖g u i j‖^2 = (if i = j then ‖g u i i‖^2 else 0) +
        (if i = j then 0 else ‖g u i j‖^2) := by
    by_cases v : i = j <;> simp [v]
  rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => q i j))]
  simp only [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  simp only [sum_ite_eq,mem_univ, if_true]
  simpa using sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

theorem spread {C D : ℝ} {f : α → ℝ}
    (h : ∀ l : ℕ, ∃ g : α → Fin l → Fin l → ℂ,
      (∀ i j, i ≠ j → Tendsto (fun u => g u i j) H (𝓝 0)) ∧
      ∀ᶠ u in H, (∀ i, ‖g u i i‖ ≤ C) ∧
        ((l:ℝ)*f u)^2 ≤ D^2 * ∑ i, ∑ j, ‖g u i j‖^2) :
    Tendsto f H (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨l,hl⟩ := exists_nat_gt (D^2 * C^2 / ε^2)
  have a : (0:ℝ) < l := lt_of_le_of_lt (by positivity) hl
  rw [div_lt_iff₀ (by positivity : 0 < ε^2)] at hl
  obtain ⟨g,d,y⟩ := h l
  have s := ((noise_limit d).const_add (l*C^2)).const_mul (D^2)
  rw [add_zero] at s
  have w : D^2 * (l*C^2) < ((l:ℝ)*ε)^2 := by
    calc
      _ = (l:ℝ)*(D^2*C^2) := by ring
      _ < (l:ℝ)*(l*ε^2) := mul_lt_mul_of_pos_left hl a
      _ = _ := by ring
  filter_upwards [y,s.eventually (gt_mem_nhds w)] with u z b
  have r := (z.2.trans (mul_le_mul_of_nonneg_left (total z.1) (sq_nonneg D))).trans_lt b
  rw [← sq_abs, abs_mul,abs_of_pos a] at r
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) r) a.le

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Width -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def gap (ρ σ : ℝ) (o : Mesh 1) := blocks ρ o - blocks σ o
def depth (ρ : ℝ) (o : Mesh 1) := width (blocks ρ o)
def price (k : ℤ) (ρ : ℝ) (o : Mesh 1) :=
  weight (beta 1 o.a) k (2*depth ρ o) (lengthA o) (lengthB o)

lemma widening (h : L ∈ sizes) (p : 0 < σ) (q : σ < ρ) (k : ℤ) :
    ∃ D : ℝ, ∀ᶠ o in approach thermalNode L, blocks σ o < blocks ρ o ∧
      price k ρ o (2*depth ρ o) = 1 ∧
      (price k ρ o (4*gap ρ σ o) * price k ρ o (2*depth σ o))^2 ≤ D^2 := by
  let T := doubleArm L (p.trans q)
  let R := doubleArm L p
  let A := physicalArm h 0
  let B := physicalArm h 1
  have a : ∀ᶠ o in approach thermalNode L, blocks σ o < blocks ρ o := by
    filter_upwards [(block_limit p (L:=L) tendsto_id).eventually_lt
      (block_limit (p.trans q) tendsto_id) q] with o c
    have d := lt_of_mul_lt_mul_left c o.pos.le
    exact_mod_cast d
  let J : Arm id (approach thermalNode L) :=
    ⟨fun o => max 2 (4 * gap ρ σ o), fun _ => le_max_left _ _,4*ρ-4*σ,by linarith,by
      refine (T.reaches.sub R.reaches).congr' ?_
      filter_upwards [a] with o e
      change o.a * (↑(2*width (blocks ρ o)):ℝ) - o.a * (↑(2*width (blocks σ o)):ℝ) = _
      have g : 2 ≤ 4*gap ρ σ o := by unfold gap; omega
      rw [max_eq_right g]
      simp only [id_eq,gap,Nat.cast_sub e.le,width,Nat.cast_mul,
        Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      ring⟩
  obtain ⟨_,f⟩ := arm_limit T R A B (spacing L) k
  obtain ⟨_,g⟩ := arm_limit T J A B (spacing L) k
  obtain ⟨D,d⟩ := (g.rexp.mul f.rexp).isBoundedUnder_le
  refine ⟨D,?_⟩
  filter_upwards [a,d] with o e b
  refine ⟨e,?_,pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_ 2⟩
  · have y : (T.len o:ℝ) ≠ 0 := by exact_mod_cast (show T.len o ≠ 0 by have := T.big o; omega)
    change weights T T A B k o = 1
    rw [weights,weight,penalty_eq T T A B k o,div_self y,one_mul,sub_self,Real.exp_zero]
  · have r : J.len o = 4*gap ρ σ o := max_eq_right (by unfold gap;omega)
    rw [← r]
    exact b

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Shrink -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def readPair (k : ℤ) (ρ : ℝ) (o : Mesh 1) (F G : Input → ℂ) :=
  innerRP (beta 1 o.a) k (pullTest (shortShape ρ o) F) (pullTest (shortShape ρ o) G)

theorem shrink {C : ℝ} {f : α → ℝ}
    (h : L ∈ sizes) (p : 0 < σ) (q : σ < ρ) (k : ℤ)
    (t : Tendsto w H (approach thermalNode L))
    (g : ∀ l : ℕ, ∃ A : α → Fin l → Input → ℂ,
      (∀ i j, i ≠ j → Tendsto (fun u => readPair k σ (w u) (A u j) (A u i)) H (𝓝 0)) ∧
      ∀ᶠ u in H, ∀ i, (∃ P, Code k (depth σ (w u)) (A u i) P) ∧
        ‖readPair k σ (w u) (A u i) (A u i)‖ ≤ C ∧
        (readPair k ρ (w u) (pad (gap ρ σ (w u)) (A u i))
          (pad (gap ρ σ (w u)) (A u i))).re = f u) :
    Tendsto f H (𝓝 0) := by
  obtain ⟨D,d⟩ := widening h p q k
  apply spread (C:=C) (D:=D)
  intro l
  obtain ⟨A,s,c⟩ := g l
  refine ⟨fun u i j => readPair k σ (w u) (A u j) (A u i),s,?_⟩
  filter_upwards [c,t.eventually d] with u a b
  refine ⟨fun i => (a i).2.1,?_⟩
  have m : gap ρ σ (w u) + depth σ (w u) + gap ρ σ (w u) = depth ρ (w u) := by
    have := b.1
    unfold depth width gap; omega
  have y := finite ((beta_pos (w u)).le) k (m:=depth σ (w u)) (2*depth ρ (w u))
    (lengthA (w u)) (lengthB (w u)) (show 0 < gap ρ σ (w u) from Nat.sub_pos_of_lt b.1)
    (A u) (fun i => (a i).1)
  dsimp only at y
  rw [m,show weight _ _ _ _ _ _ = 1 from b.2.1,one_mul] at y
  refine le_trans ?_ (y.trans (mul_le_mul_of_nonneg_right b.2.2 (by positivity)))
  have r (i : Fin l) := (a i).2.2
  unfold readPair shortShape paired doubleShape at r
  unfold pair depth
  simpa only [r, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] using
    (le_refl (((l:ℝ)*f u)^2))

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Thin -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}
def Bounds (k : ℤ) : Prop :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) {ρ : ℝ} (p : 0 < ρ)
    (P : Fin n → Label) {S : Finset (Fin n)}, Slice X S →
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n}, x.Approaches H X →
    ∃ M : ℝ, ∀ᶠ u in H, normRP (beta 1 (w u).a) k (sliceValue k h.1 p P S x false u) ≤ M

def Motion (k : ℤ) (d : ℕ) : Prop :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) {ρ : ℝ} (p : 0 < ρ)
    (P : Fin n → Label) {S : Finset (Fin n)}, Slice X S → S.card ≤ d →
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x y : Marks w n},
    x.Approaches H X → y.Approaches H X → Tendsto (changeNorm k h.1 p P S x y) H (𝓝 0)

def Thin (X : Samples n) (d : ℕ) (j : Axis) : Prop :=
  ∀ U : Finset (Fin n), (∀ i ∈ U, ∀ l ∈ U,
    Int.fract (X.2 i j) = Int.fract (X.2 l j)) → U.card ≤ d

theorem port_ready {H : Ultrafilter α} (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    Ready H k ρ w (phases X) (clusterPort k X ρ P S x) := by
  intro i _
  refine ⟨port_valid k h.1 p P S t i,?_⟩
  obtain ⟨z,f⟩ := sublimit H (fun _ => Real.sqrt_nonneg _) (a h p P (by_time X S i) t)
  refine ⟨z,f.congr fun u => ?_⟩
  rw [legNorm,port_on_short k h.1 p]
  rfl

theorem port_near (v : Motion k d) (r : Thin X d 2) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (l : y.Approaches H X)
    (j : ℝ) :
    Nearby H k ρ w j (clusterPort k X ρ P S x) (clusterPort k X ρ P S y) := by
  refine (v h p P (by_time X S j) (r _ (by_time X S j)) t l).congr fun u => ?_
  rw [changeNorm,rpDistance,← port_on_short k h.1 p P S x j u,← port_on_short k h.1 p P S y j u]
  rfl

theorem borrowed_near {H : Ultrafilter α} (v : Motion k d) (r : Thin X d 2) (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => borrowed k ρ P S x u - borrowed k ρ P S y u) H (𝓝 0) := by
  have g := all_groups k h.1 p s (x.thermal t) (port_ready (H:=H) a h p P S t)
    (port_ready (H:=H) a h p P S l) (fun i _ => port_near v r h p P S t l i)
  refine g.congr' ?_
  filter_upwards [long_eq k h.1 p P S t,long_eq k h.1 p P S l] with u b c
  exact congrArg₂ (· - ·) b c
lemma renorm_cap {H : Ultrafilter α} (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X) :
    Capped H (fun u => renormShift k ρ P i (w u)) := by
  obtain ⟨M,m⟩ := group_cap k h.1 p s (x.thermal t) ⟨_,contains_phase X i⟩
    (port_ready (H:=H) a h p P {i} t)
  refine ⟨M,?_⟩
  filter_upwards [m,long_eq k h.1 p P {i} t] with u c e
  rw [e] at c
  rw [← mean_correction _ _ _ _ _ (x.loc u i),norm_neg]
  simpa only [borrowed,basedWord,moment,prod_singleton] using c
theorem same_grid (v : Motion k d) (r : Thin X d 2) (a : Bounds k) (h : X ∈ separated n)
    (P : Fin n → Label) {x y : Marks w n} (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => localRead k P (x.obs u) - localRead k P (y.obs u)) H (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U u
  have tx : x.Approaches (U : Filter α) X := Tendsto.mono_left t u
  have ly : y.Approaches (U : Filter α) X := Tendsto.mono_left l u
  obtain ⟨ρ,p,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  let D (T : Finset (Fin n)) (u : α) :=
    (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) *
      (borrowed k ρ P T x u - borrowed k ρ P T y u)
  have b (T : Finset (Fin n)) : Tendsto (D T) (U : Filter α) (𝓝 0) :=
    (Capped.prod (A:=fun i u => renormShift k ρ P i (w u))
      (univ \ T) (fun i => renorm_cap (H:=U) a h p s P i tx)).small (borrowed_near (H:=U) v r a h p s P T tx ly)
  have m := tendsto_finsetSum ((univ : Finset (Fin n)).powerset) (fun i _ => b i)
  simp only [sum_const_zero] at m
  refine m.congr fun u => ?_
  rw [exact_recenter k ρ P x,exact_recenter k ρ P y,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => mul_sub _ _ _)

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Turn -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def turned (x : Marks w n) : Marks (rotateGrid ∘ w) n where
  loc u := (rotateObs (x.obs u)).node
  wind u := (rotateObs (x.obs u)).turns

def Stable (k : ℤ) (d : ℕ) (j : Axis) :=
  ∀ {n : ℕ} {X : Samples n}, Thin X d j → X ∈ separated n → ∀ P : Fin n → Label,
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x y : Marks w n},
    x.Approaches H X → y.Approaches H X →
    Tendsto (fun u => localRead k P (x.obs u) - localRead k P (y.obs u)) H (𝓝 0)

lemma Stable.cycle (a : Stable k d j) : Stable k d (cyc j) := by
  intro n X f h P α H w x y t l
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  have v : (turned y).Approaches H (rotateData X) := (rotate_limit X).comp l
  exact (a f (rotate_separated h) (backLabel ∘ P) u v).congr fun i =>
    congrArg₂ (· - ·) (rotate_local k P (x.obs i)) (rotate_local k P (y.obs i))

theorem stable (a : Bounds k) (v : Motion k d) (j : Axis) : Stable k d j := by
  have b : Stable k d 2 := fun r h P _ _ _ _ _ s t => same_grid v r a h P s t
  have c : Stable k d 0 := fun f h P => b.cycle f h P
  intro n X r h P α H w x y t l
  fin_cases j
  · exact c r h P t l
  · exact c.cycle r h P t l
  exact b r h P t l

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Scatter -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def Scatter (A : Fin n → ℝ) (r s : ℝ) : Prop :=
  ∀ i j, Int.fract (A i + r) ≠ Int.fract (A j + s)

lemma Scatter.flip {A : Fin n → ℝ} {r s : ℝ} (v : Scatter A r s) : Scatter A s r :=
  fun i j => (v j i).symm

lemma scatter (A : Fin n → ℝ) (l : ℕ) :
    ∃ r : Fin l → ℝ, (∀ i, 0 ≤ r i) ∧ ∀ i j, i ≠ j → Scatter A (r i) (r j) := by
  let B := fun z : Fin l × Fin l × Fin n × Fin n × ℤ =>
    ((z.2.2.2.2:ℝ) - A z.2.2.1 + A z.2.2.2.1) / ((z.1.val:ℝ) - z.2.1.val)
  have g : ¬Set.univ ⊆ Set.range B ∪ Set.range (fun z => -B z) :=
    fun u => Set.not_countable_univ (((Set.countable_range B).union (Set.countable_range _)).mono u)
  obtain ⟨t,_,f⟩ := Set.not_subset.mp g
  refine ⟨fun i => i.val * |t|,fun i => by positivity,?_⟩
  intro i j h x y b
  obtain ⟨z,w⟩ := Int.fract_eq_fract.mp b
  apply f
  suffices B (i,j,x,y,z) = |t| by
    rcases le_total 0 t with e|e
    · exact Or.inl ⟨(i,j,x,y,z), this.trans (abs_of_nonneg e)⟩
    exact Or.inr ⟨(i,j,x,y,z),by dsimp only;rw [this,abs_of_nonpos e,neg_neg]⟩
  have d : (i.val:ℝ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h))
  dsimp only [B]
  rw [div_eq_iff d]
  linarith

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Fibre -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def dispersed (X : Samples n) (S : Finset (Fin n)) (j : Axis) :=
  ∃ i ∈ S, ∃ l ∈ S, Int.fract (X.2 i j) ≠ Int.fract (X.2 l j)

theorem separates (h : X ∈ separated n) (v : Slice X S) (q : 1 < S.card) :
    ∃ j, j ≠ 2 ∧ dispersed X S j := by
  obtain ⟨i,b,l,c,e⟩ := Finset.one_lt_card.mp q
  obtain ⟨j,g,u⟩ := projected h v ⟨i,b⟩ ⟨l,c⟩ (fun a => e (congrArg Subtype.val a))
  exact ⟨j,g,i,b,l,c,fun r => by obtain ⟨z,f⟩ := Int.fract_eq_fract.mp r;exact u z f⟩

def addSide (j : Axis) (r : ℝ) (a : Axis) := if a = j then r else 0
def shifted (X : Samples n) (j : Axis) (r : Bool → ℝ)
    (e : Fin m ≃ Bool × S) (L : Period) : Samples m :=
  (L,fun i a => Marks.facePhase X (e i).1 (e i).2.val a + addSide j (r (e i).1) a)

lemma shifted_clear (h : X ∈ separated n) (v : Slice X S) (j : Axis) (r : Bool → ℝ)
    (g : j ≠ 2) (e : Fin m ≃ Bool × S) (q : L ∈ sizes) :
    shifted X j r e L ∈ separated m := by
  refine ⟨q,fun i l d => ?_⟩
  by_cases a : (e i).1 = (e l).1
  · obtain ⟨u,y,f⟩ := projected h v (e i).2 (e l).2 (fun z => d (e.injective (Prod.ext a z)))
    refine ⟨u,?_⟩
    simp only [shifted,Marks.facePhase,if_neg y,a,add_sub_add_right_eq_sub]
    exact f
  refine ⟨2,?_⟩
  simp only [shifted,Marks.facePhase,if_true,addSide,if_neg (Ne.symm g),add_zero]
  exact opposite_face _ _ a

theorem shifted_thin (g : j ≠ 2) (v : dispersed X S j) (e : Fin m ≃ Bool × S)
    {r : Bool → ℝ} (s : Scatter (fun i => X.2 i j) (r false) (r true))
    (b : S.card ≤ d+1) (L : Period) : Thin (shifted X j r e L) d j := by
  intro U f
  simp only [shifted,Marks.facePhase,if_neg g,addSide,if_true] at f
  have same (i : Fin m) (a : i ∈ U) (l : Fin m) (c : l ∈ U) : (e i).1 = (e l).1 := by
    have w := f i a l c
    cases y : (e i).1 <;> cases z : (e l).1 <;> try rfl
    · rw [y,z] at w; exact False.elim (s _ _ w)
    rw [y,z] at w; exact False.elim (s _ _ w.symm)
  let G := fun i => (e i).2.val
  have inj : Set.InjOn G U := fun i a l c h => e.injective (Prod.ext (same i a l c) (Subtype.ext h))
  have sub : U.image G ⊆ S := by
    intro i a;obtain ⟨l,_,rfl⟩ := mem_image.mp a
    exact (e l).2.property
  have ne : ¬ S ⊆ U.image G := by
    obtain ⟨i,a,l,c,t⟩ := v
    intro q
    obtain ⟨x,m,rfl⟩ := mem_image.mp (q a)
    obtain ⟨y,n,rfl⟩ := mem_image.mp (q c)
    have z := f x m y n
    rw [same x m y n,Int.fract_eq_fract,add_sub_add_right_eq_sub,← Int.fract_eq_fract] at z
    exact t z
  have p := Finset.card_lt_card (show U.image G ⊂ S from ⟨sub,ne⟩)
  rw [card_image_of_injOn inj] at p
  omega

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Ticks -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def ticks (w : Mesh 1) (j : Axis) (t : ℝ) := ⌊t * ((w.sides j).val:ℝ)⌋₊

lemma ticks_limit (j : Axis) (v : Tendsto w H (approach thermalNode L)) {t : ℝ} (b : 0 ≤ t) :
    Tendsto (fun u => (w u).a * (ticks (w u) j t:ℝ)) H (𝓝 (t * L j)) := by
  have z := (spacing L).comp v
  have c := (period_at v j).const_mul t
  have h := c.sub z
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h c ?_ ?_
  · intro u
    have g := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (t*((w u).sides j).val)) (w u).pos
    simp only [Function.comp_apply,ticks]
    linarith only [g]
  intro u
  unfold ticks
  have g := mul_le_mul_of_nonneg_left (Nat.floor_le
    (show 0 ≤ t*((w u).sides j).val by positivity)) (w u).pos.le
  linarith only [g]

def step (o : Mesh 1) (j : Axis) (r : ℝ) : Chart.Index := fun a => ticks o a (addSide j r a)

lemma step_time (o : Mesh 1) (r : ℝ) (g : j ≠ 2) : step o j r 2 = 0 := by
  simp [step,ticks,addSide,g.symm]

lemma step_limit (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (j a : Axis)
    {r : ℝ} (q : 0 ≤ r) :
    Tendsto (fun u => (step (w u) j r a:ℝ) / ((w u).sides a).val) H (𝓝 (addSide j r a)) := by
  have z := (ticks_limit a v (show 0 ≤ addSide j r a by unfold addSide;split <;> simp [q])).div
    (period_at v a) (h a).ne'
  rw [mul_div_cancel_right₀ _ (h a).ne'] at z
  exact z.congr fun u => mul_div_mul_left _ _ (w u).pos.ne'

lemma carry {n : ℕ} [NeZero n] (x : ZMod n) (u : ℕ) (b : ℤ) :
    (x.val:ℝ) / n + b + (u:ℝ) / n =
      ((x+↑u).val:ℝ)/n + ((b + ↑((x.val+u)/n):ℤ):ℝ) := by
  have y : (x+↑u).val = (x.val+u)%n := by
    rw [← ZMod.val_natCast n (x.val+u), Nat.cast_add,ZMod.natCast_zmod_val]
  rw [y,Int.cast_add,
    Int.cast_natCast]
  have g : (((x.val+u)%n:ℕ):ℝ) + n*(((x.val+u)/n:ℕ):ℝ) = x.val + (u:ℝ) :=
    by exact_mod_cast Nat.mod_add_div (x.val+u) n
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linarith

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Duo -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def duo (x y : Marks w n) (h : X.1 ∈ sizes) (p : 0 < σ)
    (j : Axis) (r : Bool → ℝ) (e : Fin m ≃ Bool × S) :
    Marks (fun u => auxiliary h p (w u)) m where
  loc u i := (joined x y h p e u).node i +
    LocalPhase.node _ (step (auxiliary h p (w u)) j (r (e i).1))
  wind u i a := (joined x y h p e u).turns i a +
    ↑((((joined x y h p e u).node i a).val + step (auxiliary h p (w u)) j (r (e i).1) a) /
      ((auxiliary h p (w u)).sides a).val)

lemma duo_limit (h : X.1 ∈ sizes) (p : 0 < σ) (j : Axis) {r : Bool → ℝ} (q : ∀ i, 0 ≤ r i)
    (e : Fin m ≃ Bool × S) (a : x.Approaches H X) (b : y.Approaches H X) :
    (duo x y h p j r e).Approaches H (shifted X j r e (dimensions h p)) := by
  have t := shorter h p (x.thermal a)
  have z := tendsto_comap_iff.mp t
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_)))
  have u : (chooseMarks x y (e i).1).Approaches H X := by
    unfold chooseMarks; split <;> assumption
  have v := ((chooseMarks x y (e i).1).twin_limit h p u (e i).1 (e i).2.val l).add
    (step_limit (shorter_pos h p) t j l (q (e i).1))
  refine v.congr fun u => ?_
  exact carry _ _ _

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Transport -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def place (v : Site N) (A : Field N → ℂ) := fun U => A (slide v U)

lemma place_fixed (v : Site N) (g : v 2 = 0) {A : Field N → ℂ}
    (f : Continuous A) (β : ℝ) (k : ℤ) :
    innerRP β k (place v A) (place v A) = innerRP β k A A := by
  symm
  rw [innerRP,innerRP,same_expectation (slide_law v) (fun U => density_slide _ U β k) _
    (inner_cont f f)]
  simp only [space_field _ g,place]

lemma q_move (o : Mesh 1) (v : Site o.sides) (k : ℤ) (l : Label) (x : Site o.sides)
    (U : Field o.sides) :
    localQ o.a (beta 1 o.a) k l (x+v) U = localQ o.a (beta 1 o.a) k l x (slide v U) := by
  have y := (LeafTest.curvature o.a (beta 1 o.a) l).translate_center (beta 1 o.a) k x v U
  simp only [LeafTest.curvature_eq] at y
  exact y.symm

def shiftBy (o : Mesh 1) (j : Axis) (r : ℝ) : Site o.sides :=
  LocalPhase.node _ (step o j r)

lemma shift_time (o : Mesh 1) (r : ℝ) (g : j ≠ 2) : shiftBy o j r 2 = 0 := by
  simp only [shiftBy,LocalPhase.node,step_time o r g,Nat.cast_zero]

def placed (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (j : Axis) (r : ℝ) (x : Marks w n) (u : α) :=
  place (shiftBy (auxiliary h p (w u)) j r) (sliceValue k h p P S x false u)

lemma placed_cont (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (j : Axis) (r : ℝ) (x : Marks w n) (u : α) :
    Continuous (placed k h p P S j r x u) :=
  (slice_cont ..).comp (by unfold slide; fun_prop)

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Joint -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def shiftedCross (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (j : Axis) (r : Bool → ℝ) (x y : Marks w n) (u : α) :=
  pairRead (beta 1 (w u).a) k (placed k h p P S j (r false) x u)
    (place (shiftBy (auxiliary h p (w u)) j (r true)) (sliceValue k h p P S y true u))

set_option maxHeartbeats 500000 in
theorem duo_read (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (x y : Marks w n) (e : Fin m ≃ Bool × S) (j : Axis) (r : Bool → ℝ) (u : α) :
    localRead k (fun j => P (e j).2.val) ((duo x y h p j r e).obs u) =
      shiftedCross k h p P S j r x y u := by
  let o := auxiliary h p (w u)
  apply congrArg (expectation (N:=o.sides) (beta 1 o.a) k)
  funext U
  let g := fun b : Bool × S => localQ o.a (beta 1 o.a) k (P b.2.val)
    ((show Site o.sides from (chooseMarks x y b.1).twinMark X σ b.1 u b.2.val) + shiftBy o j (r b.1)) U
  change ∏ i, g (e i) = _
  rw [Equiv.prod_comp e g,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  unfold g
  simp only [chooseMarks,Bool.false_eq_true,if_true,if_false,q_move]
  unfold placed place sliceValue piece
  exact congrArg₂ (· * ·)
    (prod_attach S (fun i => localQ o.a (beta 1 o.a) k (P i) (x.twinMark X σ false u i)
      (slide (shiftBy o j (r false)) U)))
    (prod_attach S (fun i => localQ o.a (beta 1 o.a) k (P i) (y.twinMark X σ true u i)
      (slide (shiftBy o j (r true)) U)))

lemma paired_read (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (g : j ≠ 2) (r : Bool → ℝ) (x y : Marks w n) (u : α) :
    innerRP (beta 1 (w u).a) k (placed k h p P S j (r false) x u)
      (placed k h p P S j (r true) y u) =
      (∏ i ∈ S, parity 2 (P i)) * shiftedCross k h p P S j r x y u := by
  unfold shiftedCross innerRP pairRead placed place sliceValue piece
  simp only [Marks.twinMark,if_true,Bool.false_eq_true,if_false,map_prod,
    ← space_field _ (shift_time _ _ g),local_mirror,prod_mul_distrib,
    mul_left_comm _ (∏ i ∈ S, parity 2 (P i)),expect_factor]
  rfl

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Small -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma off_pair (a : Bounds k) (v : Motion k d) (h : X ∈ separated n) (f : Slice X S)
    (b : S.card ≤ d+1) (p : 0 < σ) (P : Fin n → Label) (g : j ≠ 2) (c : dispersed X S j)
    {r : Bool → ℝ} (q : ∀ i, 0 ≤ r i) (s : Scatter (fun i => X.2 i j) (r false) (r true))
    {z : Marks w n} (t : x.Approaches H X) (l : y.Approaches H X) (e : z.Approaches H X) :
    Tendsto (fun u => innerRP (beta 1 (w u).a) k
      (fun U => placed k h.1 p P S j (r false) x u U - placed k h.1 p P S j (r false) y u U)
      (placed k h.1 p P S j (r true) z u)) H (𝓝 0) := by
  let D := (Fintype.equivFin (Bool × S)).symm
  have m := stable a v j (shifted_thin g c D s b _) (shifted_clear h f j r g D (shorter_pos h.1 p))
    (fun i => P (D i).2.val) (duo_limit h.1 p j q D t e) (duo_limit h.1 p j q D l e)
  have y := m.const_mul (∏ i ∈ S, parity 2 (P i))
  rw [mul_zero] at y
  refine y.congr fun u => ?_
  rw [duo_read,duo_read,inner_sub_left _ _ (placed_cont ..) (placed_cont ..) (placed_cont ..),
    paired_read k h.1 p P S g r,paired_read k h.1 p P S g r,mul_sub]

theorem off (a : Bounds k) (v : Motion k d) (h : X ∈ separated n) (f : Slice X S)
    (b : S.card ≤ d+1) (p : 0 < σ) (P : Fin n → Label) (g : j ≠ 2) (c : dispersed X S j)
    {r s : ℝ} (q : 0 ≤ r) (m : 0 ≤ s) (u : Scatter (fun i => X.2 i j) r s)
    (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun i => innerRP (beta 1 (w i).a) k
      (fun U => placed k h.1 p P S j r x i U - placed k h.1 p P S j r y i U)
      (fun U => placed k h.1 p P S j s x i U - placed k h.1 p P S j s y i U)) H (𝓝 0) := by
  let R := fun z : Bool => if z then s else r
  have z {o : Marks w n} (e : o.Approaches H X) := off_pair a v h f b p P g c (r:=R) (by intro i;cases i;exact q;exact m) u t l e
  have b' := (z t).sub (z l)
  rw [sub_zero] at b'
  refine b'.congr fun i => ?_
  exact (inner_sub_right _ _ (placed_cont k h.1 p P S j s x i)
    (placed_cont k h.1 p P S j s y i) ((placed_cont k h.1 p P S j r x i).sub
    (placed_cont k h.1 p P S j r y i))).symm

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Insert -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def translated (x : Marks w n) (X : Samples n) (σ : ℝ) (u : α) (a : Chart.Index) (i : Fin n) :=
  x.positions X σ u i + a

def ports (k : ℤ) (X : Samples n) (σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) (a : Chart.Index) (V : Input) :=
  ∏ i ∈ S, (localList (w u) P i).port (beta 1 (w u).a) k
    (shortShape σ (w u)) (translated x X σ u a i) V

lemma short_code (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ a : Chart.Index, a 2 = 0 →
      Occupied (2*blocks σ (w u)+8) (shortShape σ (w u)) 0 (ports k X σ P S x u a) := by
  filter_upwards [(shorter h p (x.thermal t)).eventually (wide_eventually (shorter_pos h p)),
    x.time_valid p t] with u b q
  change Wide (shortShape σ (w u)) at b
  intro a z
  let J := localList (w u) P
  apply occupied_prod (F:=fun i => (J i).port (beta 1 (w u).a) k
    (shortShape σ (w u)) (translated x X σ u a i))
  intro i _
  have l : translated x X σ u a i 2 ≤ 2*blocks σ (w u) := by
    simp only [translated,Pi.add_apply,z,add_zero]
    exact (q i).2
  refine ⟨(J i).port_local b _ _ (by omega),(J i).port_meas ..,(J i).port_bound ..,?_⟩
  simp only [LeafTest.port_field _ b b]
  exact ((J i).cont _).sub continuous_const

lemma port_short (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) (a : Chart.Index) :
    pullTest (shortShape σ (w u)) (ports k X σ P S x u a) =
      place (LocalPhase.node _ a) (sliceValue k h p P S x false u) := by
  funext U
  unfold pullTest ports place sliceValue piece
  apply prod_congr rfl
  intro i _
  have c := congrFun ((localList (w u) P i).port_pull (beta 1 (w u).a) k
    (shortShape σ (w u)) (translated x X σ u a i)) U
  have r := (localList (w u) P i).translate_center (beta 1 (w u).a) k
    (x.frontNode X σ u i) (LocalPhase.node _ a) U
  have g : LocalPhase.node (shortShape σ (w u)) (translated x X σ u a i) =
      LocalPhase.node _ (x.positions X σ u i) + LocalPhase.node _ a := by
    funext l; simp only [translated,LocalPhase.node,Pi.add_apply,Nat.cast_add]
  rw [g,← add_assoc] at c
  simp only [localList,LeafTest.curvature_eq] at r
  rw [localList,LeafTest.curvature_eq] at c
  exact c.trans r.symm

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Large -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def foreign (k : ℤ) (X : Samples n) (ρ σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) (U : Field (shortShape ρ (w u))) :=
  ∏ i ∈ S, (localList (w u) P i).based (beta 1 (w u).a) k
    (shortShape σ (w u)) (x.frontNode X ρ u i) U

lemma foreign_cont (k : ℤ) (X : Samples n) (ρ σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) :
    Continuous (foreign k X ρ σ P S x u) := by
  unfold foreign
  exact continuous_finsetProd _ fun i _ => ((localList (w u) P i).cont _).sub continuous_const

lemma move_node {u : α} (a : Chart.Index) (s : blocks σ (w u) < blocks ρ (w u))
    (i : Fin n) (l : 0 ≤ x.tickShift X σ u i) :
    addressed (shortShape ρ (w u)) (gap ρ σ (w u)) (translated x X σ u a i) =
      x.frontNode X ρ u i + LocalPhase.node _ a := by
  funext j
  have z : (x.tickShift X ρ u i).toNat = gap ρ σ (w u) + (x.tickShift X σ u i).toNat := by
    unfold Marks.tickShift at *
    unfold gap;omega
  by_cases g : j = 2
  · subst j
    simp only [addressed,Marks.frontNode,onAux,LocalPhase.node,Unpaired.advance,translated,
      Pi.add_apply,if_true,Marks.time_index,z,Nat.cast_add]
    abel
  simp only [addressed,Marks.frontNode,onAux,LocalPhase.node,Unpaired.advance,translated,
    Pi.add_apply,if_neg g,Marks.positions,offsets,Nat.cast_add]
  abel

lemma port_long (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (q : σ < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ a : Chart.Index,
      pullTest (shortShape ρ (w u)) (pad (gap ρ σ (w u)) (ports k X σ P S x u a)) =
        place (LocalPhase.node _ a) (foreign k X ρ σ P S x u) := by
  obtain ⟨_,z⟩ := widening h p q k
  filter_upwards [(shorter h p (x.thermal t)).eventually (wide_eventually (shorter_pos h p)),
    (shorter h (p.trans q) (x.thermal t)).eventually (wide_eventually (shorter_pos h (p.trans q))),
    x.time_valid p t,(x.thermal t).eventually z] with u b c v f
  change Wide (shortShape σ (w u)) at b
  change Wide (shortShape ρ (w u)) at c
  intro a
  funext U
  unfold pullTest pad ports place foreign
  apply prod_congr rfl
  intro i _
  rw [LeafTest.port_field _ b c,move_node a f.1 i (v i).1,LeafTest.based,LeafTest.based,
    LeafTest.shift]

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Variation -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def change (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (j : Axis) (u : α) (r : ℝ) (V : Input) :=
  let a := step (auxiliary h p (w u)) j r
  ports k X σ P S x u a V - ports k X σ P S y u a V

lemma short_change (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (j : Axis) (u : α) (r : ℝ) :
    pullTest (shortShape σ (w u)) (change k h p P S x y j u r) = fun U =>
      placed k h p P S j r x u U - placed k h p P S j r y u U := by
  unfold placed shiftBy
  rw [← port_short k h p,← port_short k h p]
  rfl

theorem cheap (a : Bounds k) (h : X ∈ separated n) (f : Slice X S) (p : 0 < σ)
    (P : Fin n → Label) (g : j ≠ 2) (t : x.Approaches H X) (l : y.Approaches H X) :
    ∃ C : ℝ, ∀ᶠ u in H, ∀ r : ℝ,
      (∃ B, Code k (depth σ (w u)) (change k h.1 p P S x y j u r) B) ∧
      ‖readPair k σ (w u) (change k h.1 p P S x y j u r) (change k h.1 p P S x y j u r)‖ ≤ C := by
  obtain ⟨A,b⟩ := a h p P f t
  obtain ⟨B,c⟩ := a h p P f l
  refine ⟨(A+B)^2,?_⟩
  filter_upwards [b,c,slice_early k h.1 p P S t,slice_early k h.1 p P S l,
    short_code k h.1 p P S t,short_code k h.1 p P S l] with u d e r s m n
  intro z
  let T := auxiliary h.1 p (w u)
  have y' := (m _ (step_time T z g)).sub (n _ (step_time T z g))
  refine ⟨code_complex k y'.support y'.meas y'.bounded,?_⟩
  let F := fun U => sliceValue k h.1 p P S x false u U - sliceValue k h.1 p P S y false u U
  change ‖innerRP _ _ _ _‖ ≤ _
  rw [short_change k h.1 p]
  change ‖innerRP _ _ (place (shiftBy T j z) F) (place (shiftBy T j z) F)‖ ≤ _
  erw [place_fixed (A:=F) _ (shift_time T z g) (r.sub s).1, sq]
  have v := (norm_difference (beta_pos (w u)).le k r s).trans (add_le_add d e)
  have q : 0 ≤ normRP (beta 1 (w u).a) k F := Real.sqrt_nonneg _
  exact (rp_schwarz (beta_pos (w u)).le k (r.sub s) (r.sub s)).trans
    (mul_le_mul v v q (q.trans v))

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Marginal -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def lateral (k : ℤ) (X : Samples n) (ρ σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) (U : Field (shortShape ρ (w u))) :=
  foreign k X ρ σ P S x u U - foreign k X ρ σ P S y u U

lemma long_change (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < σ) (q : σ < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (g : j ≠ 2)
    (t : x.Approaches H X) (l : y.Approaches H X) :
    ∀ᶠ u in H, ∀ r : ℝ,
      let F := pad (gap ρ σ (w u)) (change k h p P S x y j u r)
      let B := lateral k X ρ σ P S x y u
      readPair k ρ (w u) F F = innerRP (beta 1 (w u).a) k B B := by
  filter_upwards [port_long k h p q P S t,port_long k h p q P S l] with u c b
  intro r
  let a := step (auxiliary h p (w u)) j r
  let v := LocalPhase.node (shortShape ρ (w u)) a
  have z : v 2 = 0 := by simp only [v,LocalPhase.node,a,step_time _ _ g,Nat.cast_zero]
  have e : pullTest (shortShape ρ (w u)) (pad (gap ρ σ (w u)) (change k h p P S x y j u r)) =
      place v (lateral k X ρ σ P S x y u) := by
    funext U
    exact congrArg₂ (· - ·) (congrFun (c a) U) (congrFun (b a) U)
  dsimp only [readPair]
  rw [e]
  exact place_fixed v z ((foreign_cont ..).sub (foreign_cont ..)) _ _

theorem padding (a : Bounds k) (v : Motion k d) (h : X ∈ separated n) (f : Slice X S)
    (b : S.card ≤ d+1) (p : 0 < σ) (q : σ < ρ) (P : Fin n → Label) (g : j ≠ 2)
    (c : dispersed X S j) (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => normRP (beta 1 (w u).a) k (lateral k X ρ σ P S x y u)) H (𝓝 0) := by
  obtain ⟨C,m⟩ := cheap a h f p P g t l
  unfold normRP
  rw [← Real.sqrt_zero]
  apply Filter.Tendsto.sqrt
  apply shrink (C:=C) h.1 p q k (x.thermal t)
  intro N
  obtain ⟨r,y',z⟩ := scatter (fun i => X.2 i j) N
  refine ⟨fun u i => change k h.1 p P S x y j u (r i),?_,?_⟩
  · intro i u e
    simp only [readPair,short_change]
    exact off a v h f b p P g c (y' u) (y' i) (z u i e.symm) t l
  filter_upwards [m,long_change k h.1 p q P S g t l] with u e r'
  exact fun i => ⟨(e _).1,(e _).2,congrArg Complex.re (r' _)⟩

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Remove -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma delete {δ : Type} {A : Field N → ℂ} {G : δ → Field N → ℂ} {e : Cut N r}
    (b : 0 ≤ β) (k : ℤ) (h : Early e A)
    (S : Finset δ) (q : ∀ i ∈ S, Early e (G i)) :
    normRP β k A ≤ normRP β k (fun U => A U + ∑ i ∈ S, G i U) +
      ∑ i ∈ S, normRP β k (G i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S f ih =>
    have g : ∀ j ∈ S, Early e (G j) := fun j z => q j (mem_insert_of_mem z)
    have a : Early e (fun U => A U + ∑ i ∈ S, G i U) := by
      refine ⟨h.1.add (continuous_finsetSum S fun i z => (g i z).1),fun U => ?_⟩
      exact congrArg₂ (· + ·) (h.2 U) (sum_congr rfl (fun j z => (g j z).2 U))
    have c := norm_sum b k a (early_times (q i (mem_insert_self ..)) (-1))
    rw [normRP_mul,norm_neg,norm_one,one_mul] at c
    have y : (fun U => A U + ∑ l ∈ insert i S, G l U) =
        fun U => (A U + ∑ l ∈ S, G l U) - (-1:ℂ)*G i U := by
      funext U;rw [sum_insert f];ring
    rw [y,sum_insert f]
    exact (ih g).trans (by linarith only [c])

def rate (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ)
    (P : Fin n → Label) (o : Mesh 1) (i : Fin n) :=
  -renormShift k σ P i (auxiliary h p o)

lemma other_shape (o : Mesh 1) (h : L ∈ sizes) (p : 0 < ρ) (σ : ℝ) :
    shortShape σ (auxiliary h p o) = shortShape σ o := by
  have a (j : Axis) (g : j ≠ 2) : (auxiliary h p o).sides j = o.sides j := full_width o ρ g
  unfold shortShape lengthA lengthB
  rw [a 0 (by decide),a 1 (by decide)]
  rfl

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Recenter -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma adjust (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ) (P : Fin n → Label)
    (o : Mesh 1) (i : Fin n) (z : Site (shortShape ρ o)) (U : Field (shortShape ρ o)) :
    (localList o P i).based (beta 1 o.a) k (shortShape σ o) z U =
    localQ o.a (beta 1 o.a) k (P i) z U + rate (X:=X) k h p σ P o i := by
  have g := mean_correction k σ P i (auxiliary h p o) z
  rw [other_shape] at g
  have a := congrFun (base_invariance (localList o P i) (beta_pos o).le k
    (shortShape σ o) z) U
  simp only [localList,LeafTest.curvature_eq,center] at a
  rw [rate,← g,neg_neg,← a]
  exact (sub_add_cancel _ _).symm

lemma rebase (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) (U : Field (shortShape ρ (w u))) :
    foreign k X ρ σ P S x u U =
      ∑ T ∈ S.powerset, (∏ i ∈ S \ T, rate (X:=X) k h p σ P (w u) i) *
        sliceValue k h p P T x false u U := by
  unfold foreign
  simp only [adjust (X:=X) k h p σ P,Finset.prod_add]
  apply sum_congr rfl
  intro T _
  rw [mul_comm]
  rfl

def diff (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (x y : Marks w n) (u : α) (S : Finset (Fin n)) (U : Field (shortShape ρ (w u))) :=
  sliceValue k h p P S x false u U - sliceValue k h p P S y false u U

lemma rebase_diff (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x y : Marks w n) (u : α) (U : Field (shortShape ρ (w u))) :
    lateral k X ρ σ P S x y u U = diff k h p P x y u S U +
      ∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, rate (X:=X) k h p σ P (w u) i) *
        diff k h p P x y u T U := by
  rw [lateral,rebase k h p,rebase k h p,← sum_sub_distrib]
  simp only [← mul_sub, diff]
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S ⊆ S)),Finset.sdiff_self,prod_empty,one_mul,add_comm]

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Charges -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma rate_cap {H : Ultrafilter α} (a : Bounds k) (h : X.1 ∈ sizes)
    (p : 0 < σ) (q : σ < ρ) (P : Fin n → Label)
    (t : Tendsto w H (approach thermalNode X.1)) (i : Fin n) :
    Capped H (fun u => rate (X:=X) k h (p.trans q) σ P (w u) i) := by
  let Y := singlePoint (dimensions h (p.trans q))
  have b := one_clear (shorter_pos h (p.trans q))
  have z := Marks.model_limit (X:=Y) b.1 (shorter h (p.trans q) t)
  have u : IsSplit Y σ := by
    have e (x : ℝ) (g : x ∈ phases Y) : x = 0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g
      simp [phaseOf,Y,singlePoint]
    constructor
    · intro x g
      rw [e _ g,zero_mul,zero_add]
      change 4*σ < 4*ρ;linarith
    intro x g y l u
    exact False.elim (ne_of_lt u ((e _ g).trans (e _ l).symm))
  obtain ⟨M,d⟩ := renorm_cap (H:=H) a b p u (fun _ => P i) 0 z
  refine ⟨M,?_⟩
  filter_upwards [d] with j v
  rw [rate,norm_neg]
  exact v

lemma rate_small {H : Ultrafilter α} (a : Bounds k) (v : Motion k d)
    (h : X ∈ separated n) (f : Slice X S) (b : S.card ≤ d+1) (p : 0 < σ) (q : σ < ρ)
    (P : Fin n → Label) (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun u => ∑ T ∈ S.powerset.erase S,
      ‖∏ i ∈ S \ T, rate (X:=X) k h.1 (p.trans q) σ P (w u) i‖ *
        changeNorm k h.1 (p.trans q) P T x y u) (H : Filter α) (𝓝 0) := by
  have g (T : Finset (Fin n)) (e : T ∈ S.powerset.erase S) :
      Tendsto (fun u =>
        ‖∏ i ∈ S \ T, rate (X:=X) k h.1 (p.trans q) σ P (w u) i‖ *
          changeNorm k h.1 (p.trans q) P T x y u) (H : Filter α) (𝓝 0) := by
    obtain ⟨ne,s⟩ := mem_erase.mp e
    have r := mem_powerset.mp s
    have m := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨r,ne⟩)
    have y := v h (p.trans q) P (S:=T) (fun i g j w => f i (r g) j (r w)) (by omega) t l
    obtain ⟨M,d⟩ := Capped.prod (A:=fun i u => rate (X:=X) k h.1 (p.trans q) σ P (w u) i)
      (S \ T) (rate_cap (H:=H) a h.1 p q P (x.thermal t))
    have z := y.const_mul M
    rw [mul_zero] at z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [d] with u w
    exact mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg _)
  simpa only [sum_const_zero] using tendsto_finsetSum _ g

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Raise -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma variation_cost (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (l : y.Approaches H X) :
    ∀ᶠ u in H, changeNorm k h p P S x y u ≤
      normRP (beta 1 (w u).a) k (lateral k X ρ σ P S x y u) +
      ∑ T ∈ S.powerset.erase S, ‖∏ i ∈ S \ T, rate (X:=X) k h p σ P (w u) i‖ *
        changeNorm k h p P T x y u := by
  have e : ∀ᶠ u in H, ∀ T : Finset (Fin n), Early (edge_cut ρ (w u)) (diff k h p P x y u T) := by
    rw [eventually_all]
    intro T
    filter_upwards [slice_early k h p P T t,slice_early k h p P T l] with u a b
    exact a.sub b
  filter_upwards [e] with u a
  let D := fun T => ∏ i ∈ S \ T, rate (X:=X) k h p σ P (w u) i
  have z := delete (beta_pos (w u)).le k (a S) (S.powerset.erase S)
    (G:=fun T U => D T * diff k h p P x y u T U) (fun T _ => early_times (a T) (D T))
  simp only [normRP_mul, D, ← rebase_diff] at z
  exact z

theorem raise (a : Bounds k) (v : Motion k d) (c : 1 ≤ d) : Motion k (d+1) := by
  intro n X h ρ p P S f b α H w x y t l
  by_cases g : S.card ≤ d
  · exact v h p P f g t l
  obtain ⟨j,z,r⟩ := separates h f (by omega)
  let σ := ρ/2
  have q : 0 < σ := half_pos p
  have m : σ < ρ := half_lt_self p
  rw [tendsto_iff_ultrafilter]
  intro U e
  have tx : x.Approaches (U : Filter α) X := Tendsto.mono_left t e
  have ly : y.Approaches (U : Filter α) X := Tendsto.mono_left l e
  have u := (padding a v h f b q m P z r tx ly).add
    (rate_small (H:=U) a v h f b q m P tx ly)
  rw [zero_add] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (variation_cost k h.1 p σ P S tx ly)

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Positive -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

lemma positive {S : Matrix I I ℂ} (h : S.PosSemidef) (A : Matrix I I ℂ) :
    0 ≤ ((S*A)ᴴ * (A*S)).trace.re := by
  have u := (h.transpose.kronecker h).dotProduct_mulVec_nonneg A.vec
  rw [kronecker_mulVec_vec,transpose_transpose,star_vec_dotProduct_vec] at u
  rw [conjTranspose_mul,h.isHermitian.eq,Matrix.mul_assoc,← Matrix.mul_assoc S]
  exact (Complex.nonneg_iff.mp u).1

lemma soak (A : Reader β k b u v) (q : 0 < p) :
    A.matAt (air p) = A.H.T^p := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  simp only [Reader.matAt,air,Nat.succ_sub_one,register,A.exactRead.1.empty]

lemma shifted_pos {P : Device} (h : Code k m F P) (q : 0 < p) (z : 0 ≤ β) (u v : ℕ) :
    0 ≤ (pair β k u v (p+m) (pad p F) F).re := by
  have a : Code k (p+m) (pad p F) (nextOp (air p) P) := by
    convert (airborne k q).append h using 1
    funext U; simp only [thenRead,one_mul,pad]
  have c : Code k (p+m) F (nextOp P (air p)) := by
    rw [add_comm]
    convert h.append (airborne k q) using 1
    funext U; simp only [thenRead,mul_one]
  let A := Match.choose z k u v
  apply ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp (a.cross_limit c z A))
  intro j
  simp only [Function.comp_apply,Reader.mixedAt,Reader.measureAt,orient_re,Complex.div_ofReal_re]
  apply div_nonneg _ (signed_pos z _ _ _).le
  change 0 ≤ (((A j).matAt (air p) * (A j).matAt P)ᴴ *
    ((A j).matAt P * (A j).matAt (air p))).trace.re
  rw [soak _ q]
  exact positive ((A j).H.positive.pow p) _

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Nudge -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def nudge (x : Marks w n) (z : α → ℤ) : Marks w n where
  loc u i j := if j = 2 then (((x.loc u i j).val:ℤ) + z u : ℤ) else x.loc u i j
  wind u i j := if j = 2 then x.wind u i j + ((x.loc u i j).val + z u) /
    (((w u).sides j).val:ℤ) else x.wind u i j

lemma nudge_index (x : Marks w n) (X : Samples n) (z : α → ℤ) (u : α) (i : Fin n) :
    (nudge x z).tickShift X ρ u i = x.tickShift X ρ u i + z u := by
  simp only [Marks.tickShift,Marks.clockIndex,nudge,if_true,ZMod.val_intCast]
  have m := Int.emod_add_ediv_mul ((x.loc u i 2).val + z u) (((w u).sides 2).val:ℤ)
  linarith

lemma nudge_limit (h : X.1 ∈ sizes) (t : x.Approaches H X) {z : α → ℤ}
    (v : Tendsto (fun u => (w u).a * (z u:ℝ)) H (𝓝 0)) :
    (nudge x z).Approaches H X := by
  have a := tendsto_comap_iff.mp (x.thermal t)
  refine tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds (a.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  by_cases b : j = 2
  · subst j
    have c := (x.sample_at t i 2).add (v.div (period_at (x.thermal t) 2) (h 2).ne')
    rw [zero_div,add_zero] at c
    refine c.congr fun u => ?_
    simp only [Marks.obs,nudge,if_true,Pi.div_apply,mul_div_mul_left _ _ (w u).pos.ne']
    have g := congrArg (Int.cast : ℤ → ℝ)
      (Int.emod_add_ediv_mul ((x.loc u i 2).val + z u) (((w u).sides 2).val:ℤ))
    rw [← ZMod.val_intCast] at g
    push_cast at g ⊢
    have b : 0 < (((w u).sides 2).val:ℝ) := Nat.cast_pos.mpr ((w u).sides 2).pos
    field_simp
    linarith
  simpa only [Marks.obs,nudge,if_neg b] using x.sample_at t i j

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Track -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def track (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label)
    (x : Marks w n) (i : Fin n) (u : α) : Path (shortShape ρ (w u)) where
  atTime z := (localList (w u) P i).centered (beta 1 (w u).a) k
    (x.frontNode X ρ u i + clockStep _ z)
  cont _ := ((localList (w u) P i).cont _).sub continuous_const
  cov t s U := by rw [LeafTest.translate_center,clock_add,add_assoc]

lemma front {i : Fin n} {u : α} {z : ℤ}
    (a : 0 ≤ x.tickShift X ρ u i) (b : 0 ≤ y.tickShift X ρ u i)
    (e : y.tickShift X ρ u i = x.tickShift X ρ u i + z)
    (g : ∀ j, j ≠ 2 → y.loc u i j = x.loc u i j) :
    y.frontNode X ρ u i = x.frontNode X ρ u i + clockStep _ z := by
  funext j
  by_cases l : j = 2
  · subst j
    have h := congrArg (Int.cast : ℤ → ZMod (shortShape ρ (w u) 2).val)
      (show ((y.tickShift X ρ u i).toNat:ℤ) = (x.tickShift X ρ u i).toNat + z by omega)
    simp only [Int.cast_add,Int.cast_natCast] at h
    simp only [Marks.frontNode,onAux,Pi.add_apply,LocalPhase.node,Marks.time_index,
      h,clockStep,Pi.single_eq_same,add_assoc]
  simp only [Marks.frontNode,onAux,Pi.add_apply,LocalPhase.node,Marks.positions,
    offsets,if_neg l,Pi.sub_apply,g j l,clockStep,Pi.single_eq_of_ne l,add_zero]

lemma at_track (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (i : Fin n) (x : Marks w n) (u : α) :
    (track k X ρ P x i u).atTime 0 = sliceValue k h p P {i} x false u := by
  funext U
  simp only [track,clockStep,Int.cast_zero,Pi.single_zero,add_zero,localList,
    LeafTest.curvature_eq,sliceValue,piece,prod_singleton,Marks.twinMark,Bool.false_eq_true,if_false]
  rfl

lemma track_nudge (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (i : Fin n) (t : x.Approaches H X) {z : α → ℤ}
    (v : Tendsto (fun u => (w u).a * (z u:ℝ)) H (𝓝 0)) :
    ∀ᶠ u in H, (track k X ρ P x i u).atTime (z u) =
      sliceValue k h p P {i} (nudge x z) false u := by
  filter_upwards [x.time_valid p t,(nudge x z).time_valid p (nudge_limit h t v)] with u a b
  have y := front (a i).1 (b i).1 (nudge_index x X z u i)
    (fun j l => by simp only [nudge,if_neg l])
  rw [← at_track]
  simp only [track,y,clockStep,Int.cast_zero,Pi.single_zero,add_zero]

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Range -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

def tiny (H : Filter α) (w : α → Mesh 1) (z : α → ℤ) :=
  Tendsto (fun u => (w u).a * (z u:ℝ)) H (𝓝 0)

lemma tiny.times {z : α → ℤ} (g : tiny H w z) (r : ℤ) : tiny H w (fun u => r * z u) := by
  unfold tiny at *
  simpa only [Int.cast_mul,mul_left_comm (r:ℝ),mul_zero] using g.const_mul (r:ℝ)

lemma singleton_slice (X : Samples n) (i : Fin n) : Slice X {i} := by
  intro j v l q
  rw [mem_singleton.mp v,mem_singleton.mp q]

theorem track_bounds (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X) {z : α → ℤ} (v : tiny H w z) :
    ∃ M : ℝ, ∀ l : ℤ, ∀ᶠ u in H,
      Early (edge_cut ρ (w u)) ((track k X ρ P x i u).atTime (l*z u)) ∧
      normRP (beta 1 (w u).a) k ((track k X ρ P x i u).atTime (l*z u)) ≤ M := by
  let D : Filter (ℤ × α) := ⨆ l : ℤ, Filter.map (fun u => (l,u)) H
  let W := fun q : ℤ × α => w q.2
  let Y : Marks W n := ⟨fun q => x.loc q.2,fun q => x.wind q.2⟩
  let Z := fun q : ℤ × α => q.1 * z q.2
  have y : Y.Approaches D X := by
    unfold Marks.Approaches D
    rw [tendsto_iSup]
    intro l; rw [tendsto_map'_iff];exact t
  have r : tiny D W Z := by
    unfold tiny D
    rw [tendsto_iSup]
    intro l;rw [tendsto_map'_iff];exact v.times l
  have d := nudge_limit h.1 y r
  obtain ⟨M,b⟩ := a h p P (singleton_slice X i) d
  have c := (slice_early k h.1 p P {i} d).and b
  unfold D at c
  rw [eventually_iSup] at c
  refine ⟨M,fun l => ?_⟩
  filter_upwards [track_nudge k h.1 p P i t (v.times l),eventually_map.mp (c l)] with u e f
  rw [e]
  exact f

end Gram

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Checkpoint -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Gram
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
open Torus.Bridge.Strip
variable {u v b p t : ℕ} {F G : Input → ℂ} {P Q : Device}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

/-- Every order of slice continuity follows from the bounds at all orders
and continuity for a single field. -/
theorem all_motion (a : Bounds k) (v : Motion k 1) (d : ℕ) : Motion k (d+1) := by
  induction d with
  | zero => exact v
  | succ d ih => exact raise a ih (by omega)

/-- The bounds quantify over moving marks, even within one limiting time slice. -/
theorem compactness_test (k : ℤ) : OneMove k ↔ Bounds k ∧ Motion k 1 := by
  rw [← one_move_iff]
  constructor
  · intro c
    constructor
    · intro n X h ρ p P S f α H w x t
      exact (c h p P f t t).1
    intro n X h ρ p P S f _ α H w x y t l
    exact (c h p P f t l).2
  rintro ⟨a,v⟩ n X h ρ p P S f α H w x y t l
  exact ⟨a h p P f t,all_motion a v S.card h p P f (by omega) t l⟩

variable {δ η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

/-- Exact fixed-torus criterion. Bounds and one-field motion supply
compactness. The prescribed samples still have to converge. -/
theorem construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ (Bounds k.natAbs ∧ Motion k.natAbs 1) ∧
      ScheduledLimits k.natAbs δ B D := by
  rw [scheduled_target k u v b f p, compactness_test]

theorem current_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * d) (r : Jet.Tested η d k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ (Bounds k.natAbs ∧ Motion k.natAbs 1) ∧
      Jet.Settled k.natAbs δ F B D := by
  rw [Jet.fixed_torus k u v h b f p t y r, compactness_test]

end Gram

end YMCS.Marked.XJ.Match.Cross
end
