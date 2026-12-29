import CrossSlabPositive

/-!
# Slab estimates on powers of the actual calibrated transfer matrix

Only the three block norms and a trial lower bound need estimates.
The eigenvectors, normalization and ordered list are the project's own.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexOrder
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff

variable {g R x y M : ℝ} {r : ℕ} {k : ℤ} {P : Period → ℝ} {F : Box}
variable {α w : ℕ → ℝ} {X : ℕ → ℝ} {U : Set (ℝ × ℝ)}
variable {H : Strip.Cutoff.Panel} {δ c D : ℝ} {m : ℕ}

abbrev V (H : Strip.Cutoff.Panel) := EuclideanSpace ℂ H.J
def tick (H : Strip.Cutoff.Panel) (m : ℕ) : V H →L[ℂ] V H := (Matrix.toEuclideanLin (H.T ^ m)).toContinuousLinearMap
def frame (H : Strip.Cutoff.Panel) := H.positive.isHermitian.eigenvectorBasis

lemma tick_sym (H : Strip.Cutoff.Panel) (m : ℕ) : Sym (tick H m) :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (H.positive.isHermitian.pow m)

lemma tick_one (H : Strip.Cutoff.Panel) (i : H.J) :
    tick H 1 (frame H i) = ((basis H).e i : ℂ) • frame H i := by
  unfold tick
  rw [pow_one, Complex.coe_smul]
  change Matrix.toEuclideanLin H.T _ = _
  change WithLp.toLp 2 (H.T.mulVec (frame H i).ofLp) = _
  have a := H.positive.isHermitian.mulVec_eigenvectorBasis i
  change H.T.mulVec (frame H i).ofLp = (basis H).e i • (frame H i).ofLp at a
  rw [a]
  rfl

lemma tick_eigen (H : Strip.Cutoff.Panel) (m : ℕ) (i : H.J) :
    tick H m (frame H i) = (((basis H).e i ^ m : ℝ) : ℂ) • frame H i := by
  induction m with
  | zero =>
    change Matrix.toEuclideanLin (H.T ^ 0) _ = _
    simp
  | succ m ih =>
    have h : tick H (m+1) = tick H m * tick H 1 := by
      ext v j
      change Matrix.toEuclideanLin (H.T ^ (m+1)) v j =
        Matrix.toEuclideanLin (H.T ^ m) (Matrix.toEuclideanLin (H.T ^ 1) v) j
      simp [pow_succ]
    rw [h,mul_apply_eq_comp,tick_one,map_smul,ih,smul_smul,
      pow_succ',Complex.ofReal_mul]

lemma tick_top (H : Strip.Cutoff.Panel) (i : H.J) : (basis H).e i ≤ Strip.Cutoff.raw H 0 := by
  obtain ⟨j,rfl⟩ := (listing H).surjective i
  have a : 0 < Fintype.card H.J := Nat.zero_lt_of_lt j.isLt
  simp only [Strip.Cutoff.raw,pad,dif_pos a]
  exact sorted H (show (⟨0,a⟩ : Fin (Fintype.card H.J)) ≤ j from Nat.zero_le _)

lemma tick_coeff (H : Strip.Cutoff.Panel) (m : ℕ) (v : V H) (i : H.J) :
    Complex.re (⟪v,frame H i⟫_ℂ * ⟪frame H i,tick H m v⟫_ℂ) =
      ((basis H).e i ^ m) * Complex.re (⟪v,frame H i⟫_ℂ * ⟪frame H i,v⟫_ℂ) := by
  rw [← tick_sym H m, tick_eigen,inner_smul_left,Complex.conj_ofReal,
    mul_left_comm,Complex.re_ofReal_mul]

lemma coeff_nn (H : Strip.Cutoff.Panel) (v : V H) (i : H.J) :
    0 ≤ Complex.re (⟪v,frame H i⟫_ℂ * ⟪frame H i,v⟫_ℂ) := by
  rw [← inner_conj_symm,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma tick_rayleigh (H : Strip.Cutoff.Panel) (m : ℕ) (v : V H) :
    Complex.re ⟪v,tick H m v⟫_ℂ ≤ Strip.Cutoff.raw H 0 ^ m * ‖v‖^2 := by
  have a : ‖v‖^2 = Complex.re ⟪v,v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [a,← (frame H).sum_inner_mul_inner v v,← (frame H).sum_inner_mul_inner v (tick H m v),
    Complex.re_sum,Complex.re_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [tick_coeff]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ((basis H).nn i) (tick_top H i) m)
    (coeff_nn H v i)

lemma tick_positive (H : Strip.Cutoff.Panel) (m : ℕ) : (tick H m).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨tick_sym H m,fun v => ?_⟩
  rw [tick_sym H m]
  apply Complex.nonneg_iff.mpr
  constructor
  · rw [← (frame H).sum_inner_mul_inner v (tick H m v),Complex.re_sum]
    apply sum_nonneg
    intro i _
    rw [tick_coeff]
    exact mul_nonneg (pow_nonneg ((basis H).nn i) m) (coeff_nn H v i)
  have a := congrArg Complex.im (inner_conj_symm (tick H m v) v)
  rw [Complex.conj_im,tick_sym H m] at a
  linarith

def BoundOnMatrix (H : Strip.Cutoff.Panel) (δ : ℝ) (r : ℕ) (M : ℝ) :=
  Fintype.card H.J ≤ r ∨
  ∃ (m : ℕ) (u : V H) (D f h b : ℝ)
    (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B) (_ : FiniteDimensional ℂ B)
    (Q S : V H →L[ℂ] V H) (R : V H →ₗ[ℂ] B),
    0 < m ∧ ‖u‖ = 1 ∧ 0 < D ∧ D ≤ Complex.re ⟪u,tick H m u⟫_ℂ ∧
    0 ≤ f ∧ Module.finrank ℂ B ≤ r ∧ Cuts Q S R ∧ Estimates (tick H m) Q S D f h b ∧
    top f h b ≤ exp (-M*(δ*m))

lemma tick_ratio (p : 0 < δ) (c : ℝ) (l : 0 < Strip.Cutoff.raw H 0 ^ m) (i : ℕ) :
    Strip.Cutoff.raw H 0 ^ m * thermal (Strip.Cutoff.weights H c δ) (δ*m) i =
      Strip.Cutoff.raw H i ^ m := by
  unfold thermal
  have a := power_tick p H c m
  unfold Strip.Cutoff.power at a
  rw [a,a]
  have b := exp_pos (-(m:ℝ)*c)
  field_simp

lemma card_of_positive (p : 0 < δ) (a : 0 < Strip.Cutoff.weights H c δ r) :
    r < Fintype.card H.J := by
  by_contra m
  have b : 0 < 1/δ := by positivity
  simp only [Strip.Cutoff.weights,Strip.Cutoff.raw,pad,dif_neg m,mul_zero,
    Real.zero_rpow b.ne',lt_self_iff_false] at a

theorem matrix_witness (p : 0 < δ) (c : ℝ) (b : BoundOnMatrix H δ r M) :
    Witness (Strip.Cutoff.weights H c δ) r M := by
  intro a
  have l := card_of_positive p a
  obtain k|⟨m,u,D,f,h,z,B,g,j,bf,Q,S,R,pos,norm,d,y,o,n,cuts,est,test⟩ := b
  · exact (l.not_ge k).elim
  have e := y.trans (tick_rayleigh H m u)
  rw [norm,one_pow,mul_one] at e
  have w := d.trans_le e
  let s : Fin (r+1) → Fin (Fintype.card H.J) := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective s := fun i j h => Fin.ext (congrArg (fun j : Fin (Fintype.card H.J) => j.val) h)
  refine ⟨V H,inferInstance,inferInstance,B,g,j,bf,tick H m,Q,S,R,
    (frame H) ∘ listing H ∘ s,δ*m,Strip.Cutoff.raw H 0 ^ m,D,f,h,z,by positivity,
    w,d,e,o,n,tick_sym H m,cuts,est,test,
    (frame H).orthonormal.comp _ ((listing H).injective.comp inj),?_⟩
  intro i
  rw [tick_ratio p c w]
  have v : i.val < Fintype.card H.J := (s i).isLt
  simp only [Function.comp_apply,tick_eigen,Strip.Cutoff.raw,pad,dif_pos v,s]

end YMCS.Five.Exterior.Slab
