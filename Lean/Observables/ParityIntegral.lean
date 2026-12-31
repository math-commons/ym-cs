import ParityClover

/-!
# The bare integral for the level-one test

Both reference subtractions cancel. The determinant enters linearly through
its imaginary part. A strict margin on arbitrarily fine meshes at ONE fixed
physical separation is equivalent to a negative continuum response.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Torus.ParityClover
open YMCS.Marked

variable {N : Shape} {g L t β : ℝ}

/-- No reference cube, division by det, or choice of a phase branch. -/
def phaseIntegral (β : ℝ) (x y : Site N) : ℝ :=
  ∫ U : Field N, gauge β U * (dirac U).det.im *
    (Y β U x diagonal).re * (Y β U y shear).re ∂prior N

lemma Y_im (β : ℝ) (x : Site N) (p : Label) (U : Field N) : (Y β U x p).im = 0 := by
  have e := congrArg Complex.im (Y_real β U x p)
  rw [Complex.star_def, Complex.conj_im] at e
  linarith

lemma uncentered (a β : ℝ) (k : ℤ) (m : ℕ+) (x : Fin 2 → Site N) :
    moment a β k m (labels diagonal shear) x =
      expectation β k (fun U => Y β U (x 0) diagonal * Y β U (x 1) shear) /
        ((a:ℂ)^6) := by
  let c := center β k m diagonal
  let A := fun U : Field N => Y β U (x 0) diagonal
  let B := fun U : Field N => Y β U (x 1) shear
  have z : center β k m shear = 0 :=
    Half.off_diag β k (0 : Site (cube m)) shear (by decide)
  have off : expectation β k B = 0 := Half.off_diag β k (x 1) shear (by decide)
  have ha : Continuous A := Y_continuous β _ _
  have hb : Continuous B := Y_continuous β _ _
  have hi : Integrable (fun U => density β k U * (A U * B U)) (prior N) :=
    ((density_continuous _ _).mul (ha.mul hb)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun U => density β k U * B U) (prior N) :=
    ((density_continuous _ _).mul hb).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : (fun U => ∏ j, Q a β k m (labels diagonal shear j) (x j) U) =
      fun U => (A U * B U - c * B U) / ((a:ℂ)^6) := by
    funext U
    rw [Fin.prod_univ_two]
    change ((A U - c) / (a:ℂ)^3) * ((B U - center β k m shear) / (a:ℂ)^3) = _
    rw [z, sub_zero, div_mul_div_comm, ← pow_add, sub_mul]
  rw [moment, e]
  change _ = expectation β k (fun U => A U * B U) / _
  unfold expectation at off ⊢
  simp_rw [← mul_div_assoc, mul_sub, mul_left_comm (density β k _) c]
  rw [integral_div, integral_sub hi (hj.const_mul c), integral_const_mul, div_right_comm,
    sub_div, mul_div_assoc, off, mul_zero, sub_zero]

lemma phase_eq (β : ℝ) (x y : Site N) :
    phaseIntegral β x y =
      (∫ U, density β 1 U * (Y β U x diagonal * Y β U y shear) ∂prior N).im := by
  have hi : Integrable (fun U => density β 1 U *
      (Y β U x diagonal * Y β U y shear)) (prior N) :=
    ((density_continuous _ _).mul
      ((Y_continuous β _ _).mul (Y_continuous β _ _))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine Eq.trans ?_ (integral_im hi)
  unfold phaseIntegral
  apply integral_congr_ae
  filter_upwards with U
  change _ = (density β 1 U * (Y β U x diagonal * Y β U y shear)).im
  simp [density,determinant,Complex.mul_im,Complex.mul_re,Y_im,mul_assoc]

theorem level_one_integral (a : ℝ) (hb : 0 ≤ β) (m : ℕ+) (x : Fin 2 → Site N) :
    (moment a β 1 m (labels diagonal shear) x).im =
      phaseIntegral β (x 0) (x 1) / ((Z N β 1).re * a^6) := by
  rw [uncentered, expectation, ← Complex.ofReal_pow, Complex.div_ofReal_im,
    (strict_trace N hb 1).1, Complex.div_ofReal_im, Complex.ofReal_re,
    phase_eq, div_div]

/-- Positive denominator of the signed test for every observation. -/
def scale (g : ℝ) (o : Observation L 2) : ℝ :=
  (Z o.grid.sides (beta g o.grid.a) 1).re * o.grid.a^6

def numerator (g : ℝ) (o : Observation L 2) : ℝ :=
  phaseIntegral (beta g o.grid.a) (o.node 0) (o.node 1)

lemma beta_pos (hg : 0 < g) (o : Observation L 2) : 0 < beta g o.grid.a :=
  div_pos (by norm_num) (mul_pos o.grid.pos hg)

lemma scale_pos (hg : 0 < g) (o : Observation L 2) : 0 < scale g o :=
  mul_pos (strict_trace _ (beta_pos hg o).le 1).2 (pow_pos o.grid.pos 6)

theorem bare_limit (hg : 0 < g) (h : Geometry L t) :
    Tendsto (fun o : Observation L 2 => numerator g o / scale g o)
      (approach fieldNode (sites L t)) (𝓝 (mixed hg h 1).im) := by
  have f := ((Continuum.correlation_limit hg 1 h.side (labels diagonal shear)).2 _ h.two).2
  exact (Complex.continuous_im.continuousAt.tendsto.comp f).congr fun o =>
    level_one_integral _ (beta_pos hg o).le _ _

/-- The bound concerns a signed Haar integral. Its margin is independent
of the mesh size and the target positions do not change with ε. -/
def Margin (g L t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ o : Observation L 2,
    dist (fieldNode o) ((0:ℝ), sites L t) < ε ∧
    numerator g o ≤ -δ * scale g o

theorem negative_iff (hg : 0 < g) (h : Geometry L t) :
    (mixed hg h 1).im < 0 ↔ Margin g L t := by
  have f := bare_limit hg h
  haveI := ((Continuum.correlation_limit hg 1 h.side (labels diagonal shear)).2 _ h.two).1
  constructor
  · intro hn
    let δ := -(mixed hg h 1).im / 2
    have hd : 0 < δ := half_pos (neg_pos.mpr hn)
    refine ⟨δ, hd, fun ε he => ?_⟩
    have u := f.eventually (gt_mem_nhds (show (mixed hg h 1).im < -δ by
      dsimp [δ]; linarith))
    have v : Tendsto (fieldNode (R := L) (n := 2)) (approach fieldNode (sites L t))
        (𝓝 ((0:ℝ), sites L t)) := tendsto_comap
    obtain ⟨o, b, a⟩ := ((Metric.tendsto_nhds.mp v ε he).and u).exists
    exact ⟨o, b, (div_le_iff₀ (scale_pos hg o)).mp (le_of_lt a)⟩
  rintro ⟨δ, hd, witness⟩
  by_contra! hn
  have u := f.eventually (lt_mem_nhds
    (show -δ < (mixed hg h 1).im by linarith))
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp u)
  obtain ⟨o, b, a⟩ := witness ε he
  have c : -δ < numerator g o / scale g o := sub b o rfl
  exact (not_le_of_gt c) ((div_le_iff₀ (scale_pos hg o)).mpr a)

theorem signal_iff (hg : 0 < g) (h : Geometry L t) :
    Signal hg h ↔ Margin g L t :=
  ⟨fun s => (negative_iff hg h).mp s.negative,
    fun m => signal_of_negative hg h ((negative_iff hg h).mpr m)⟩

#print axioms uncentered
#print axioms level_one_integral
#print axioms bare_limit
#print axioms signal_iff

end YMCS.Torus.ParityClover
end
