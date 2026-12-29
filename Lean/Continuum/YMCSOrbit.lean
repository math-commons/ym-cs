import YMCSCollection

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

/-- Only an eventual upper bound on the reading at separation 4/3. -/
def Budget (p : Label) (G : Samples 2 → ℂ) :=
  ∃ H : ℝ, ∀ᶠ n in atTop, row p G n 1 ≤ H

/-- At some fixed positive integer the unit drop is eventually arbitrarily small. -/
def NoDrift (p : Label) (G : Samples 2 → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ᶠ n in atTop, loss p G n (j+1) ≤ ε

def FirstCurvature (p : Label) (G : Samples 2 → ℂ) :=
  ∃ B : ℝ, ∀ᶠ n in atTop, curve (row p G n) 1 ≤ B

lemma drop_step (a : RealizesPair k p G) (w : j ≤ n) :
    loss p G n (j+1) ≤ loss p G n j := by
  rw [← sub_nonneg,OffsetYM.next]
  exact fixed_nonneg a w

lemma drop_down (a : RealizesPair k p G) (h : j ≤ m) (w : m ≤ n) :
    loss p G n m ≤ loss p G n j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (drop_step a (by omega : m ≤ n)).trans (ih (by omega))

theorem spent (a : RealizesPair k p G) (w : m ≤ n) :
    (m:ℝ) * loss p G n m ≤ row p G n 1 - row p G n (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := (mul_le_mul_of_nonneg_left (drop_step a (by omega : m ≤ n))
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)).trans (ih (by omega))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (add_le_add_left t _).trans_eq ?_
    rw [loss]
    ring

theorem terminal (a : RealizesPair k p G) (w : m ≤ n) :
    (m:ℝ) * loss p G n m ≤ row p G n 1 := by
  have h := (a.positive (room (show m+1 ≤ n+2 by omega))).1
  exact (spent a w).trans (sub_le_self _ h)

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

theorem of_anchor (h : Anchored p G) : Budget p G := by
  obtain ⟨z,l⟩ := h
  exact ⟨z+1,(l.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ b => b.le⟩

lemma first_bound (a : RealizesPair k p G) (u : Budget p G) : FirstCurvature p G := by
  obtain ⟨H,h⟩ := u
  refine ⟨H,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n y w
  have t := terminal a (show 1 ≤ n by omega)
  rw [Nat.cast_one,one_mul] at t
  rw [← OffsetYM.next]
  exact (sub_le_self _ (OffsetYM.positive a w)).trans (t.trans y)

theorem no_drift (a : RealizesPair k p G) (u : Budget p G) : NoDrift p G := by
  obtain ⟨H,h⟩ := u
  intro ε v
  obtain ⟨j,z⟩ := exists_nat_gt (H/ε)
  refine ⟨j,?_⟩
  filter_upwards [h,eventually_ge_atTop (j+1)] with n y r
  have b := ((terminal a r).trans y).trans_lt ((div_lt_iff₀ v).mp z)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((j+1:ℕ):ℝ))
  rw [Nat.cast_succ] at b ⊢
  linarith only [v,b]

lemma small_terminal (u : NoDrift p G) (a : RealizesPair k p G) (l : Tendsto M atTop atTop)
    (w : ∀ᶠ n in atTop, M n ≤ n) {ε : ℝ} (v : 0 < ε) :
    ∀ᶠ n in atTop, loss p G n (M n) ≤ ε := by
  obtain ⟨j,h⟩ := u ε v
  filter_upwards [h,l.eventually (eventually_ge_atTop (j+1)),w] with n y r t
  exact (drop_down a r t).trans y

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

lemma earlier (a : RealizesPair k p G) (l : m ≤ n)
    (t : curve (row p G n) m ≤ C * φ^m) (r : curve (row p G n) 1 ≤ B)
    (v : 0 < φ) (q : j+1 ≤ m) :
    curve (row p G n) (j+1) ≤ (B+φ*C) * φ^j := by
  have h := (div_le_iff₀ (by positivity : 0 < φ^m)).mpr t
  refine (fixed_compare a v q l).trans ((add_le_add
    (mul_le_mul_of_nonneg_left r (pow_nonneg v.le j))
    (mul_le_mul_of_nonneg_left h (pow_nonneg v.le (j+1)))).trans_eq ?_)
  rw [pow_succ]
  ring

theorem finite_transfer (a : RealizesPair k p G) (l : m ≤ n)
    (t : curve (row p G n) m ≤ C * φ^m) (z : curve (row p G n) 1 ≤ B)
    (v : 0 < φ) (r : φ < 1) (q : j+1 ≤ m) :
    loss p G n (j+1) ≤ loss p G n m + |(B+φ*C)/(1-φ)| * φ^j := by
  refine (integrate r (fun i u => earlier a l t z v u) q).trans ?_
  exact add_le_add le_rfl (mul_le_mul (le_abs_self _) (sub_le_self _ (by positivity))
    (sub_nonneg.mpr (pow_le_pow_of_le_one v.le r.le (by omega : j ≤ m-1))) (abs_nonneg _))

theorem envelope (a : RealizesPair k p G) (b : FirstCurvature p G)
    (u : NoDrift p G) (d : Triple p G μ) (v : 0 < μ) : ∃ K, Envelope p G μ K := by
  obtain ⟨B,y⟩ := b
  obtain ⟨M,C,l,h⟩ := d
  let θ := exp (-μ)
  have w : 0 < θ := exp_pos _
  have r : θ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr v)
  refine ⟨1 + |(B + θ*C)/(1-θ)|,fun j => ?_⟩
  have g := small_terminal u a l (h.mono fun _ t => t.1) (pow_pos w j)
  filter_upwards [g,y,h,l.eventually (eventually_ge_atTop (j+1))] with n z t f s
  refine ⟨OffsetYM.positive a (s.trans f.1),?_⟩
  rw [add_mul,one_mul]
  exact (finite_transfer a f.1 f.2 t w r s).trans (add_le_add z le_rfl)

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

lemma envelope_drop (u : Envelope p G μ B) : Drop p G μ := by
  have y (j : ℕ) : ∀ᶠ n in atTop, j+1 ≤ n ∧ loss p G n (j+1) ≤ B * exp (-μ)^j :=
    (eventually_ge_atTop _).and ((u j).mono fun _ w => w.2)
  obtain ⟨N,l,t⟩ := SlowModes.select_slowly CircleCubes.step_pos CircleCubes.scale_limit y
  refine ⟨fun n => N n+1,B / exp (-μ),
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) l,?_⟩
  filter_upwards [t] with n s
  have e := s.2
  simp only [loss,row,Nat.cast_add,Nat.cast_one] at e
  refine ⟨s.1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  refine e.trans_eq ?_
  rw [pow_succ]
  field_simp

lemma envelope_small (u : Envelope p G μ B) (v : 0 < μ) : NoDrift p G := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr v))).const_mul B
  rw [mul_zero] at h
  intro ε q
  obtain ⟨j,y⟩ := (h.eventually (gt_mem_nhds q)).exists
  exact ⟨j,(u j).mono fun _ w => w.2.trans y.le⟩

theorem exact_obstruction (a : RealizesPair k p G) (b : Curvatures p G F) (v : 0 < μ) :
    Drop p G μ ↔ Triple p G μ ∧ NoDrift p G := by
  constructor
  · intro d
    obtain ⟨_,w⟩ := OffsetYM.uniform a b d v
    exact ⟨triple_of_drop a d,envelope_small w v⟩
  rintro ⟨d,u⟩
  have y : FirstCurvature p G :=
    ⟨F 1+1,((b 1 one_pos).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨_,w⟩ := envelope a y u d v
  exact envelope_drop w

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

/-- For m ≥ 1, choose the largest j ≤ m−1 with m φ^j ≥ 1. The pair starts at j+1. -/
def index (φ : ℝ) (m : ℕ) :=
  Nat.findGreatest (fun j => 1 ≤ (m:ℝ)*φ^j) (m-1)

lemma spec (v : 1 ≤ m) : index φ m + 1 ≤ m ∧ 1 ≤ (m:ℝ)*φ^(index φ m) := by
  have r : index φ m ≤ m-1 := Nat.findGreatest_le _
  refine ⟨by omega,Nat.findGreatest_spec (P:=fun j : ℕ => 1 ≤ (m:ℝ)*φ^j) (Nat.zero_le (m-1)) ?_⟩
  rw [pow_zero,mul_one]
  exact_mod_cast v

theorem grows (v : 0 < φ) : Tendsto (index φ) atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  have y := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1/φ^j))
  filter_upwards [y,eventually_ge_atTop (j+1)] with m w h
  exact Nat.le_findGreatest (show j ≤ m-1 by omega) ((div_le_iff₀ (pow_pos v _)).mp w)

lemma at_index (a : RealizesPair k p G) (l : m ≤ n) (h : 1 ≤ m)
    (w : row p G n 1 ≤ B) (t : curve (row p G n) m ≤ C * φ^m)
    (v : 0 < φ) (r : φ < 1) :
    loss p G n (index φ m+1) ≤ (|B| + |(B+φ*C)/(1-φ)|)*φ^(index φ m) := by
  have z : curve (row p G n) 1 ≤ B := by
    have y := terminal a (h.trans l)
    rw [Nat.cast_one,one_mul] at y
    have y' : 0 ≤ loss p G n 2 := by
      rw [loss,sub_nonneg]
      exact a.decreasing (room (show 2 ≤ n+2 by omega)) (room (show 2+1 ≤ n+2 by omega))
        (by norm_num)
    rw [← OffsetYM.next]
    exact (sub_le_self _ y').trans (y.trans w)
  obtain ⟨u,g⟩ := spec (φ:=φ) h
  rw [add_mul]
  refine (finite_transfer a l t z v r u).trans (add_le_add ?_ le_rfl)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m from Nat.cast_pos.mpr h)
  rw [mul_left_comm (m:ℝ)]
  exact (terminal a l).trans ((w.trans (le_abs_self _)).trans
    (le_mul_of_one_le_right (abs_nonneg _) g))

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

theorem pair_iff_triple (a : RealizesPair k p G) (b : Budget p G) (v : 0 < μ) :
    Drop p G μ ↔ Triple p G μ := by
  refine ⟨triple_of_drop a,fun d => ?_⟩
  obtain ⟨B,w⟩ := b
  obtain ⟨M,C,l,t⟩ := d
  let θ := exp (-μ)
  let K := |B| + |(B+θ*C)/(1-θ)|
  have y : 0 < θ := exp_pos _
  have r : θ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr v)
  refine ⟨fun n => index θ (M n)+1,K/θ,
    tendsto_atTop_mono (fun n => Nat.le_succ (index θ (M n))) ((grows y).comp l),?_⟩
  filter_upwards [w,t,l.eventually (eventually_ge_atTop 1)] with n z h q
  have e := at_index a h.1 q z h.2 y r
  refine ⟨(spec (φ:=θ) q).1.trans h.1,?_⟩
  change _ ≤ K / θ * θ^(index θ (M n)+1)
  have g : loss p G n (index θ (M n)+1) ≤ K / θ * θ^(index θ (M n)+1) := by
    refine e.trans_eq ?_
    rw [pow_succ]
    change K * θ^(index θ (M n)) = _
    field_simp
  simpa only [loss,row,Nat.cast_add,Nat.cast_one] using g

open MeasureTheory SlowModes
open YMCS.Five.Exterior.Strip

/-- The same one-anchor reconstruction, with only a late curvature bound. -/
theorem one_anchor_triple (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Triple p G μ) (v : 0 < μ) (z : Anchored p G) :
    ∃ ν : FiniteMeasure Heat,
      (∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
        Tendsto (fun n => covariance p G n (T n+1)) atTop (𝓝 (physical ν x : ℂ))) ∧
      (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
      Cutoff.Words.Reconstruct.Gap (TimeSector.model ν) μ ∧
      (0 < F 2 → Cutoff.Words.Reconstruct.Excited (TimeSector.model ν)) :=
  one_anchor a b ((pair_iff_triple a (of_anchor z) v).mpr d) v z

end YMCS.Marked.EliminateDrift
end

end

section
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped Topology
namespace YMCS.Marked.EliminateDrift
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

/-- The earlier index is logarithmic in the original triple location. -/
theorem index_formula (v : 0 < μ) (q : 1 ≤ m) :
    index (exp (-μ)) m = min (m-1) ⌊log (m:ℝ) / μ⌋₊ := by
  have z : 0 < (m:ℝ) := Nat.cast_pos.mpr q
  have l : 0 ≤ log (m:ℝ) / μ := div_nonneg (log_nonneg (by exact_mod_cast q)) v.le
  have r (j : ℕ) : 1 ≤ (m:ℝ)*exp (-μ)^j ↔ j ≤ ⌊log (m:ℝ)/μ⌋₊ := by
    rw [Nat.le_floor_iff l,le_div_iff₀ v,le_log_iff_exp_le z,← exp_nat_mul,mul_neg,
      exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
  obtain ⟨b,g⟩ := spec (φ:=exp (-μ)) q
  apply le_antisymm (le_min (by omega) ((r _).mp g))
  exact Nat.le_findGreatest (min_le_left _ _) ((r _).mpr (min_le_right _ _))

end YMCS.Marked.EliminateDrift
end

end

/- CloverConnectedSquare -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma list_square (s : ListSpectrum) (j : ℕ) (u : ℝ) :
    2*u * (moment s j - moment s (j+1)) ≤
      curve (moment s) j + u^2 * moment s j := by
  rw [curve_modes, CutSpectra.moment, CutSpectra.moment, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ,bump]
  have y := mul_nonneg (mul_nonneg (s.charge i) (pow_nonneg (s.positive i) j))
    (sq_nonneg (1 - s.mode i - u))
  linarith only [y]

theorem reflection_square (a : RealizesPair k p G) (r : j ≤ n) (u : ℝ) :
    2*u * loss p G n j ≤ curve (row p G n) j + u^2 * row p G n j := by
  have h := fixed_row a (show j ≤ n+2 by omega)
  apply le_of_tendsto_of_tendsto
    ((h.sub (fixed_row a (show j+1 ≤ n+2 by omega))).const_mul (2*u))
    ((fixed_curve a r).add (h.const_mul (u^2)))
  filter_upwards with i
  obtain ⟨s,t⟩ := unit_moments k p n i
  rw [curve_entry t r,t _ (by omega),t _ (by omega)]
  exact list_square _ _ _

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedSlope -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma discriminant {b d c : ℝ} (h : ∀ u : ℝ, 2*u*d ≤ c + u^2*b) (v : 0 ≤ b) :
    d^2 ≤ b*c := by
  rcases v.eq_or_lt with e|e
  · by_cases r : d = 0
    · rw [r,← e]; simp
    have t := h ((c+1)/(2*d))
    rw [← e,mul_zero,add_zero] at t
    have w : 2*((c+1)/(2*d))*d = c+1 := by field_simp
    linarith only [t,w]
  have t := h (d/b)
  field_simp at t
  nlinarith only [t]

theorem slope_sq (a : RealizesPair k p G) (r : j ≤ n) :
    loss p G n j ^ 2 ≤ row p G n j * curve (row p G n) j :=
  discriminant (reflection_square a r) (a.positive (room (by omega : j ≤ n+2))).1

theorem log_convex (a : RealizesPair k p G) (r : j ≤ n) :
    row p G n (j+1)^2 ≤ row p G n j * row p G n (j+2) := by
  have t := slope_sq a r
  rw [loss,curve] at t
  linarith only [t]

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedHalf -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma half_sq (μ : ℝ) (m : ℕ) : (exp (-(μ/2))^m)^2 = exp (-μ)^m := by
  rw [← pow_mul,mul_comm,pow_mul,sq,← exp_add]
  congr 2
  ring

theorem same_time (a : RealizesPair k p G) (r : m ≤ n)
    (b : row p G n m ≤ H) (t : curve (row p G n) m ≤ K * exp (-μ)^m) :
    loss p G n m ≤ ((K+H)/2) * exp (-(μ/2))^m := by
  let q := exp (-(μ/2))^m
  have v : 0 < q := by unfold q; positivity
  have e : q^2 = exp (-μ)^m := half_sq _ _
  have h := (reflection_square a r q).trans
    (add_le_add t (mul_le_mul_of_nonneg_left b (sq_nonneg q)))
  rw [← e] at h
  change _ ≤ _ * q
  apply le_of_mul_le_mul_left _ v
  linarith only [h]

lemma reading_le (a : RealizesPair k p G) (s : j ≤ m) (r : m ≤ n+2) :
    row p G n m ≤ row p G n j :=
  a.decreasing (room (s.trans r)) (room r) (by exact_mod_cast s)

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedLate -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

/-- Test the prescribed triple itself. Its index stays visible in all conclusions. -/
def Probe (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) (M : ℕ → ℕ) :=
  Tendsto M atTop atTop ∧ ∃ K : ℝ, ∀ᶠ n in atTop, M n ≤ n ∧
    curve (row p G n) (M n) ≤ K * exp (-μ)^(M n)

/-- This bound is required only at the late time. -/
def LateBound (p : Label) (G : Samples 2 → ℂ) (M : ℕ → ℕ) :=
  ∃ H : ℝ, ∀ᶠ n in atTop, row p G n (M n) ≤ H

lemma Probe.triple (d : Probe p G μ M) : Triple p G μ := by
  obtain ⟨l,K,h⟩ := d
  exact ⟨M,K,l,h⟩

lemma Probe.inside (d : Probe p G μ M) : ∀ᶠ n in atTop, M n ≤ n := by
  obtain ⟨_,_,h⟩ := d
  exact h.mono fun _ t => t.1

lemma late_bound (a : RealizesPair k p G) (d : Probe p G μ M) (z : Budget p G) :
    LateBound p G M := by
  obtain ⟨H,h⟩ := z
  refine ⟨H,?_⟩
  filter_upwards [h,d.1.eventually (eventually_ge_atTop 1),d.inside] with n w r t
  exact (reading_le a r (t.trans (by omega))).trans w

theorem same_location (a : RealizesPair k p G) (d : Probe p G μ M) (z : LateBound p G M) :
    ∃ L : ℝ, ∀ᶠ n in atTop, loss p G n (M n) ≤ L * exp (-(μ/2))^(M n) := by
  obtain ⟨H,h⟩ := z
  obtain ⟨_,K,t⟩ := d
  exact ⟨(K+H)/2,(h.and t).mono fun _ r => same_time a r.2.1 r.1 r.2.2⟩

theorem late_slope (a : RealizesPair k p G) (v : 0 < μ) (d : Probe p G μ M)
    (z : LateBound p G M) :
    Tendsto (fun n => (M n:ℝ) * loss p G n (M n)) atTop (𝓝 0) := by
  obtain ⟨L,h⟩ := same_location a d z
  have r := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 (exp_pos (-(μ/2))).le
    (exp_lt_one_iff.mpr (by linarith))).comp d.1).const_mul L
  rw [mul_zero] at r
  apply squeeze_zero' _ _ r
  · filter_upwards [d.inside] with n y
    exact mul_nonneg (by positivity) (OffsetYM.positive a y)
  filter_upwards [h] with n y
  simp only [Function.comp_apply,pow_one,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left y (by positivity)

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedChords -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

variable {i l : ℕ}
local notation "val" => CutSpectra.moment

lemma left_chord (s : ListSpectrum) (u : i ≤ j) (w : j ≤ m) :
    ((j:ℝ)-i)*(val s m - val s (m+1)) ≤ val s i - val s j := by
  induction u with
  | refl => simp
  | @step j _ ih =>
    have a := ih (by omega)
    have b := Midpoint.slopes s (by omega : j ≤ m)
    rw [Nat.cast_succ]
    linarith only [a,b]

lemma right_chord (s : ListSpectrum) (u : m ≤ l) :
    val s m - val s l ≤ ((l:ℝ)-m)*(val s m - val s (m+1)) := by
  induction u with
  | refl => simp
  | @step l u ih =>
    have b := Midpoint.slopes s u
    rw [Nat.cast_succ]
    linarith only [ih,b]

lemma chords (s : ListSpectrum) (u : i ≤ j) (w : j ≤ m) (r : m ≤ l) :
    ((j:ℝ)-i)*(val s m - val s l) ≤ ((l:ℝ)-m)*(val s i - val s j) := by
  refine (mul_le_mul_of_nonneg_left (right_chord s r)
    (sub_nonneg.mpr (Nat.cast_le.mpr u))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (left_chord s u w) (sub_nonneg.mpr (Nat.cast_le.mpr r))

def gridTime (i : ℕ) (x : ℝ) := (atIndex i x:ℝ)*spacingAt i

lemma gridTime_limit (h : 0 ≤ x) : Tendsto (fun i => gridTime i x) atTop (𝓝 x) := by
  have z := scale_limit.const_sub x
  rw [sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le z tendsto_const_nhds
  · intro i
    have y := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one
      (x/spacingAt i)).le (CircleCubes.step_pos i).le
    rw [div_mul_cancel₀ _ (CircleCubes.step_pos _).ne'] at y
    unfold gridTime atIndex
    linarith only [y]
  intro i
  have y := CircleCubes.step_pos i
  exact (le_div_iff₀ y).mp (Nat.floor_le (div_nonneg h y.le))

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedConvex -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

variable {u v : ℝ}

lemma index_mono (i : ℕ) (h : x ≤ y) : atIndex i x ≤ atIndex i y :=
  Nat.floor_mono (div_le_div_of_nonneg_right h (CircleCubes.step_pos i).le)

def sample (p : Label) (G : Samples 2 → ℂ) (n : ℕ) (x : ℝ) :=
  (covariance p G n x).re

theorem continuum_chords (a : RealizesPair k p G) (l : 0 ≤ x) (h : x ≤ y)
    (w : y ≤ u) (r : u ≤ v) (t : v ≤ duration n) :
    (y-x)*(sample p G n u - sample p G n v) ≤
    (v-u)*(sample p G n x - sample p G n y) := by
  have hx : x ∈ Set.Icc 0 (duration n) := ⟨l,h.trans (w.trans (r.trans t))⟩
  have hy : y ∈ Set.Icc 0 (duration n) := ⟨l.trans h,w.trans (r.trans t)⟩
  have hu : u ∈ Set.Icc 0 (duration n) := ⟨hy.1.trans w,r.trans t⟩
  have hv : v ∈ Set.Icc 0 (duration n) := ⟨hu.1.trans r,t⟩
  have z (b : ℝ) (hb : b ∈ Set.Icc 0 (duration n)) :
      Tendsto (fun i => (lattice k p n i b).re) atTop (𝓝 (sample p G n b)) :=
    (Complex.continuous_re.tendsto _).comp (a.fixed hb)
  apply le_of_tendsto_of_tendsto
    (((gridTime_limit hy.1).sub (gridTime_limit hx.1)).mul ((z u hu).sub (z v hv)))
    (((gridTime_limit hv.1).sub (gridTime_limit hu.1)).mul ((z x hx).sub (z y hy)))
  filter_upwards with i
  obtain ⟨s,e⟩ := path_measurement k (fits p n i)
  have b (c : ℝ) (hc : c ∈ Set.Icc 0 (duration n)) :
      (lattice k p n i c).re = CutSpectra.moment s (atIndex i c) := by
    rw [CircleCubes.lattice,e _ ((atIndex_le i (⟨c,hc⟩ : Interval n)).trans (Nat.le_succ _)),Complex.ofReal_re]
  rw [b x hx,b y hy,b u hu,b v hv]
  simp only [gridTime,← sub_mul,mul_right_comm _ (spacingAt i)]
  exact mul_le_mul_of_nonneg_right
    (chords s (index_mono i h) (index_mono i w) (index_mono i r))
    (CircleCubes.step_pos i).le

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedLine -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

/-- Subtract the line through the two readings at m and m+1. -/
def residual (p : Label) (G : Samples 2 → ℂ) (n m : ℕ) (x : ℝ) :=
  sample p G n x - row p G n m - ((m:ℝ)-x)*loss p G n m

lemma at_end (p : Label) (G : Samples 2 → ℂ) (n m : ℕ) :
    residual p G n m m = 0 := by
  simp [residual,sample,row]

theorem residual_down (a : RealizesPair k p G) (r : m ≤ n) (l : 0 ≤ x) (h : x ≤ y)
    (w : y ≤ m) : residual p G n m y ≤ residual p G n m x := by
  have v := (room (show m+1 ≤ n+2 by omega)).2
  rw [Nat.cast_succ] at v
  have t := continuum_chords a l h w (le_add_of_nonneg_right one_pos.le) v
  simp only [residual,loss,row,Nat.cast_succ,sample] at t ⊢
  linarith only [t]

lemma residual_pos (a : RealizesPair k p G) (r : m ≤ n) (l : 0 ≤ x) (w : x ≤ m) :
    0 ≤ residual p G n m x := by
  rw [← at_end p G n m]
  exact residual_down a r l w le_rfl

lemma residual_step (p : Label) (G : Samples 2 → ℂ) (n m i : ℕ) :
    residual p G n m i - residual p G n m (↑(i+1:ℕ)) =
      loss p G n i - loss p G n m := by
  simp only [residual,sample,loss,row,Nat.cast_succ]
  ring

lemma residual_curve (p : Label) (G : Samples 2 → ℂ) (n m : ℕ) (x : ℝ) :
    residual p G n m (x+1) - 2*residual p G n m (x+1+1) +
      residual p G n m (x+1+1+1) = ClovDiff.diff p G n x := by
  simp only [residual,sample,ClovDiff.diff]
  ring

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedTelescope -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma sum_steps {f : ℕ → ℝ} (r : φ < 1) (h : ∀ i : ℕ, j ≤ i → i < m →
    f i - f (i+1) ≤ K*φ^i) (u : j ≤ m) :
    f j - f m ≤ K/(1-φ)*(φ^j - φ^m) := by
  induction u with
  | refl => simp
  | @step m w ih =>
    have y := ih fun i l a => h i l (by omega)
    have e : K/(1-φ)*(φ^j - φ^(m+1)) = K/(1-φ)*(φ^j - φ^m) + K*φ^m := by
      have z := sub_pos.mpr r
      rw [pow_succ]
      field_simp
      ring
    rw [e]
    linarith only [y,h m w (by omega)]

def amp (φ B C : ℝ) := |(B+φ*C)/(1-φ)| / (1-φ)

theorem bound_at (a : RealizesPair k p G) (l : m ≤ n)
    (t : curve (row p G n) m ≤ C * φ^m) (z : curve (row p G n) 1 ≤ B)
    (v : 0 < φ) (r : φ < 1) (u : j+1 ≤ m) :
    residual p G n m (↑(j+1:ℕ)) ≤ amp φ B C * φ^j := by
  have b := sum_steps (K:=|(B+φ*C)/(1-φ)|)
    (f:=fun i => residual p G n m (↑(i+1:ℕ))) r (m:=m-1) (j:=j)
    (fun i _ h => by
      rw [residual_step]
      linarith only [finite_transfer a l t z v r (show i+1 ≤ m by omega)])
    (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),at_end,sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg v.le _))
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr r.le)))

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedTail -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

def sequence (p : Label) (G : Samples 2 → ℂ) (M : ℕ → ℕ) (T : ℕ → ℝ) (j n : ℕ) :=
  residual p G n (M n) (T n+j+1)

def Small (A : ℕ → ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, |A j n| ≤ ε

theorem uniform_tail (a : RealizesPair k p G) (b : FirstCurvature p G)
    (v : 0 < μ) (d : Probe p G μ M) :
    ∃ L : ℝ, ∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
      ∀ j, ∀ᶠ n in atTop, |sequence p G M T j n| ≤ L * exp (-μ)^j := by
  obtain ⟨B,h⟩ := b
  obtain ⟨l,C,t⟩ := d
  refine ⟨amp (exp (-μ)) B C,fun x w T u j => ?_⟩
  have y := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp l
  filter_upwards [h,t,u.eventually (lt_mem_nhds w),u.eventually (gt_mem_nhds (lt_add_one x)),
    y.eventually (eventually_ge_atTop (x+1+j+1))] with n z e q f g
  change x+1+j+1 ≤ (M n:ℝ) at g
  have m : T n+j+1 ≤ (M n:ℝ) := by linarith only [g,f]
  have o : (↑(j+1:ℕ):ℝ) ≤ T n+j+1 := by rw [Nat.cast_succ]; linarith only [q]
  have r : j+1 ≤ M n := by exact_mod_cast o.trans m
  rw [sequence,abs_of_nonneg (residual_pos a e.1 (by positivity) m)]
  exact (residual_down a e.1 (by positivity) o m).trans
    (bound_at a e.1 e.2 z (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr v)) r)

theorem tail (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) :
    Small (sequence p G M T) := by
  have y : FirstCurvature p G :=
    ⟨F 1+1,((b 1 one_pos).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨L,e⟩ := uniform_tail a y v d
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr v))).const_mul L
  rw [mul_zero] at z
  intro ε q
  filter_upwards [z.eventually (gt_mem_nhds q)] with j r
  exact (e x w T u j).mono fun _ f => f.trans r.le

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedRectangles -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

variable {A : ℕ → ℕ → ℝ}

/-- A zero limit for each unit second difference gives zero for any fixed rectangle. -/
def ZeroCurves (A : ℕ → ℕ → ℝ) :=
  ∀ i, Tendsto (fun n => A i n - 2*A (i+1) n + A (i+2) n) atTop (𝓝 0)

lemma rectangle_unit (e : ZeroCurves A) (i m : ℕ) :
    Tendsto (fun n => A i n - A (i+1) n - (A (i+m) n - A (i+m+1) n)) atTop (𝓝 0) := by
  induction m with
  | zero => simp only [Nat.add_zero,sub_self]; exact tendsto_const_nhds
  | succ m ih =>
    have y := ih.add (e (i+m))
    rw [add_zero] at y
    apply y.congr
    intro n
    rw [← Nat.add_assoc]
    ring

lemma rectangle (e : ZeroCurves A) (i j m : ℕ) :
    Tendsto (fun n => A i n - A (i+j) n - (A (i+m) n - A (i+j+m) n)) atTop (𝓝 0) := by
  induction j with
  | zero => simp only [Nat.add_zero,sub_self]; exact tendsto_const_nhds
  | succ j ih =>
    have y := ih.add (rectangle_unit e (i+j) m)
    rw [add_zero] at y
    apply y.congr
    intro n
    rw [show i+j.succ = i+j+1 by omega, show i+j+1+m = i+j+m+1 by omega]
    ring

theorem remove_line (e : ZeroCurves A) (b : Small A) :
    Tendsto (A 0) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε v => ?_
  obtain ⟨j,t⟩ := (eventually_atTop.1 (b (ε/5) (by positivity)))
  have y := Metric.tendsto_nhds.mp (rectangle e 0 j j) (ε/5) (by positivity)
  filter_upwards [y,t j le_rfl,t (j+j) (by omega)] with n h a c
  simp only [Nat.zero_add,Real.dist_eq,sub_zero,abs_lt] at h ⊢
  rw [abs_le] at a c
  constructor <;> linarith only [v,h,a,c]

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedWeight -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

def undo (μ E : ℝ) := ((1 - exp (-max μ E))^2)⁻¹

lemma undo_nonneg (μ E : ℝ) : 0 ≤ undo μ E := inv_nonneg.mpr (sq_nonneg _)

lemma undo_meas (μ : ℝ) : Measurable (undo μ) := by unfold undo; fun_prop

lemma undo_bound (v : 0 < μ) (E : ℝ) : undo μ E ≤ ((1 - exp (-μ))^2)⁻¹ := by
  have z : 0 < 1 - exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr v))
  apply inv_anti₀ (sq_pos_of_pos z)
  have b : 1 - exp (-μ) ≤ 1 - exp (-max μ E) := by
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) _
  exact pow_le_pow_left₀ z.le b _

def tilt (v : 0 < μ) (ν : FiniteMeasure Heat) : FiniteMeasure Heat :=
  ⟨(ν : Measure Heat).withDensity (fun x => ENNReal.ofReal (undo μ (level x))),
    isFiniteMeasure_withDensity_ofReal
      (((integrable_const (((1 - exp (-μ))^2)⁻¹)).mono'
        ((undo_meas μ).comp level_meas).aestronglyMeasurable (by
          filter_upwards with x
          rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (undo_nonneg _ _)]
          exact undo_bound v _)).hasFiniteIntegral)⟩


end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedDensity -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma tilt_integral (v : 0 < μ) (ν : FiniteMeasure Heat) {f : ℝ → ℝ} (h : Measurable f) :
    ∫ E, f E ∂(spectral (tilt v ν) : Measure ℝ) =
      ∫ E, undo μ E * f E ∂(spectral ν : Measure ℝ) := by
  have t : Measurable (fun x => ENNReal.ofReal (undo μ (level x))) :=
    ((undo_meas μ).comp level_meas).ennreal_ofReal
  change (∫ E, f E ∂Measure.map level
    (((ν : Measure Heat).withDensity (fun x => ENNReal.ofReal (undo μ (level x)))).restrict alive)) =
    ∫ E, undo μ E * f E ∂Measure.map level ((ν : Measure Heat).restrict alive)
  rw [integral_map level_meas.aemeasurable h.aestronglyMeasurable,
    integral_map (f:=fun E => undo μ E * f E) level_meas.aemeasurable ((undo_meas μ).mul h).aestronglyMeasurable,
    restrict_withDensity live_meas,
    integral_withDensity_eq_integral_toReal_smul t (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (undo_nonneg _ _),smul_eq_mul]

lemma tilt_clean (v : 0 < μ) (c : ClovDiff.Clean ν μ) :
    ClovDiff.Clean (tilt v ν) μ := by
  have h : (spectral (tilt v ν) : Measure ℝ) ≪ (spectral ν : Measure ℝ) :=
    ((withDensity_absolutelyContinuous (ν : Measure Heat)
      (fun x => ENNReal.ofReal (undo μ (level x)))).restrict alive).map level_meas
  exact ⟨h c.1,h c.2⟩

lemma above (c : ClovDiff.Clean ν μ) :
    ∀ᵐ E ∂(spectral ν : Measure ℝ), μ ≤ E := by
  have h : ∀ᵐ E ∂(spectral ν : Measure ℝ), E ≠ 0 := by
    simpa [ae_iff] using c.1
  have y : ∀ᵐ E ∂(spectral ν : Measure ℝ), E ∉ Set.Ioo 0 μ := by
    simpa [ae_iff,Set.Ioo] using c.2
  filter_upwards [h,y,(spectral_laplace ν).positive] with E p q r
  exact le_of_not_gt fun z => q ⟨lt_of_le_of_ne r (Ne.symm p),z⟩

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedTransform -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma second_transform (ν : FiniteMeasure Heat) (h : 0 ≤ x) :
    physical ν x - 2 * physical ν (x+1) + physical ν (x+1+1) =
      ∫ E, exp (-x*E)*(1-exp (-E))^2 ∂(spectral ν : Measure ℝ) := by
  have w := spectral_laplace ν
  have l := w.finite h
  have r := (w.finite (show 0 ≤ x+1 by linarith)).const_mul 2
  have t := w.finite (show 0 ≤ x+1+1 by linarith)
  unfold physical
  rw [← integral_const_mul,← integral_sub l r,← integral_add (f:=fun E => exp (-x*E) - 2*exp (-(x+1)*E)) (l.sub r) t]
  refine integral_congr_ae (.of_forall fun E => ?_)
  dsimp only
  rw [show -(x+1+1)*E = -(x+1)*E + -E by ring,exp_add,
    show -(x+1)*E = -x*E + -E by ring,exp_add]
  ring

theorem inverse_difference (v : 0 < μ) (c : ClovDiff.Clean ν μ) (h : 0 ≤ x) :
    physical (tilt v ν) x - 2 * physical (tilt v ν) (x+1) +
      physical (tilt v ν) (x+1+1) = physical ν x := by
  rw [second_transform _ h,tilt_integral v ν (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [above c] with E l
  have b := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (v.trans_le l)))
  rw [undo,max_eq_right l]
  field_simp

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedDecay -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

theorem decays (c : ClovDiff.Clean ν μ) :
    Tendsto (physical ν) atTop (𝓝 0) := by
  have t := (spectral_laplace ν).vacuum
  rwa [measureReal_def,c.1,ENNReal.toReal_zero] at t

lemma error_small {A : ℕ → ℕ → ℝ} (e : Small A) (c : ClovDiff.Clean ν μ) (x : ℝ) :
    Small (fun j n => A j n - physical ν (x+j)) := by
  have w : Tendsto (fun j : ℕ => x+j) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  intro ε v
  have u := Metric.tendsto_nhds.mp ((decays c).comp w) (ε/2) (by positivity)
  filter_upwards [e (ε/2) (by positivity),u] with j r t
  filter_upwards [r] with n s
  rw [Function.comp_apply,Real.dist_eq,sub_zero,abs_lt] at t
  rw [abs_le] at s ⊢
  constructor <;> linarith only [s,t]

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedInvert -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma error_curve (e : ClovDiff.Moving p G ν) (v : 0 < μ) (c : ClovDiff.Clean ν μ)
    (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) (M : ℕ → ℕ) :
    ZeroCurves (fun j n => sequence p G M T j n - physical (tilt v ν) (x+j)) := by
  intro j
  have g : 0 < x+j := by positivity
  have y := (e _ g _ (u.add_const (j:ℝ))).sub_const (physical ν (x+j))
  rw [sub_self] at y
  apply y.congr
  intro n
  rw [← residual_curve p G n (M n),← inverse_difference v c g.le]
  simp only [sequence,Nat.cast_succ,← add_assoc]
  ring

theorem affine_limit (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (e : ClovDiff.Moving p G ν)
    (c : ClovDiff.Clean ν μ) (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) :
    Tendsto (fun n => residual p G n (M n) (T n+1)) atTop (𝓝 (physical (tilt v ν) x)) := by
  have h := remove_line (error_curve e v c w u M)
    (error_small (tail a b v d w u) (tilt_clean v c) x)
  simp only [sequence,Nat.cast_zero,add_zero] at h
  simpa only [sub_add_cancel,zero_add] using h.add_const (physical (tilt v ν) x)

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedEquivalent -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

theorem same_null_sets (v : 0 < μ) (ν : FiniteMeasure Heat) (A : Set ℝ) :
    (spectral (tilt v ν) : Measure ℝ) A = 0 ↔ (spectral ν : Measure ℝ) A = 0 := by
  let f (x : Heat) := ENNReal.ofReal (undo μ (level x))
  have t : Measurable f := ((undo_meas μ).comp level_meas).ennreal_ofReal
  have h : ∀ᵐ x ∂(ν : Measure Heat), f x ≠ 0 := by
    filter_upwards with x
    have l := v.trans_le (le_max_left μ (level x))
    have r := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr l))
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_pos r))).ne'
  exact ⟨fun w => ((withDensity_absolutelyContinuous' t.aemeasurable h).restrict alive).map level_meas w,
    fun w => ((withDensity_absolutelyContinuous (ν : Measure Heat) f).restrict alive).map level_meas w⟩

open TimeSector Cutoff.Words.Reconstruct

theorem same_signal (v : 0 < μ) (c : ClovDiff.Clean ν μ)
    (e : Determines (fun j => F (j+1)) ν) :
    Excited (model (tilt v ν)) ↔ 0 < F 2 := by
  rw [← ClovDiff.active c e,scalar_excited,scalar_excited,pos_iff_ne_zero,pos_iff_ne_zero]
  exact not_congr (same_null_sets v ν _)

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedComplex -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

def adjusted (p : Label) (G : Samples 2 → ℂ) (n m : ℕ) (x : ℝ) :=
  covariance p G n x - covariance p G n m -
    ((m:ℂ) - (x:ℂ)) * (covariance p G n m - covariance p G n (↑(m+1:ℕ)))

lemma complex_real (a : RealizesPair k p G) (r : m ≤ n) (w : x ∈ Set.Icc 0 (duration n)) :
    (residual p G n m x:ℂ) = adjusted p G n m x := by
  simp only [residual,sample,loss,row,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,(a.positive w).2,(a.positive (room (show m ≤ n+2 by omega))).2,
    (a.positive (room (show m+1 ≤ n+2 by omega))).2,adjusted]

def Affine (p : Label) (G : Samples 2 → ℂ) (M : ℕ → ℕ) (ν : FiniteMeasure Heat) :=
  ∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
    Tendsto (fun n => adjusted p G n (M n) (T n+1)) atTop (𝓝 (physical ν x:ℂ))

theorem complex_affine (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (e : ClovDiff.Moving p G ν)
    (c : ClovDiff.Clean ν μ) : Affine p G M (tilt v ν) := by
  intro x w T u
  apply (affine_limit a b v d e c w u).ofReal.congr'
  filter_upwards [d.inside,eventually_inside (w:=id) tendsto_id (show 0 < x+1 by positivity)
    (u.add_const 1)] with n h r
  exact complex_real a h r

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedFlat -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

def Centered (p : Label) (G : Samples 2 → ℂ) (M : ℕ → ℕ) (ν : FiniteMeasure Heat) :=
  ∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
    Tendsto (fun n => covariance p G n (T n+1) - covariance p G n (M n))
      atTop (𝓝 (physical ν x:ℂ))

lemma slope_term (a : RealizesPair k p G) (v : 0 < μ) (d : Probe p G μ M)
    (z : LateBound p G M) (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) :
    Tendsto (fun n => ((M n:ℝ)-T n)*loss p G n (M n)) atTop (𝓝 0) := by
  have b := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp d.1
  have t : ∀ᶠ n in atTop, T n ≤ (M n:ℝ) :=
    (u.eventually (gt_mem_nhds (lt_add_one x))).and
      (b.eventually (eventually_ge_atTop (x+1))) |>.mono fun _ h => h.1.le.trans h.2
  apply squeeze_zero' _ _ (late_slope a v d z)
  · filter_upwards [d.inside,t] with n h s
    exact mul_nonneg (sub_nonneg.mpr s) (OffsetYM.positive a h)
  filter_upwards [d.inside,u.eventually (lt_mem_nhds w)] with n h s
  exact mul_le_mul_of_nonneg_right (sub_le_self _ s.le) (OffsetYM.positive a h)

theorem centered_of_late (a : RealizesPair k p G) (v : 0 < μ) (d : Probe p G μ M)
    (z : LateBound p G M) (b : Affine p G M ν) : Centered p G M ν := by
  intro x w T u
  have r := (slope_term a v d z (show 0 < x+1 by positivity) (u.add_const 1)).ofReal
  rw [Complex.ofReal_zero] at r
  have y := (b x w T u).add r
  rw [add_zero] at y
  apply y.congr'
  filter_upwards [d.inside] with n h
  simp only [loss,row,adjusted,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,
    (a.positive (room (show M n ≤ n+2 by omega))).2,
    (a.positive (room (show M n+1 ≤ n+2 by omega))).2,sub_add_cancel]

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedResult -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

open TimeSector Cutoff.Words.Reconstruct

/-- One and the same positive law works for every passing late probe. -/
theorem connected_sector (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Triple p G μ) :
    ∃ η : FiniteMeasure Heat, ClovDiff.Clean η μ ∧
      (Excited (model η) ↔ 0 < F 2) ∧
      (∀ s : ℝ≥0, ∀ z : Space (model η), ‖Cutoff.Words.Reconstruct.T s z‖ ≤
        exp (-(s:ℝ)*μ)*‖z‖) ∧
      ∀ M, Probe p G μ M → Affine p G M η ∧ (LateBound p G M → Centered p G M η) := by
  obtain ⟨ν,e,t,w,_⟩ := ClovDiff.difference_sector a b v
  have c := w.mpr d
  have y := tilt_clean v c
  refine ⟨tilt v ν,y,same_signal v c t,fun s z => ?_,fun M h => ?_⟩
  · exact gap_iff_ker.mp (scalar_gap.mpr y.2) s z (ClovDiff.no_fixed y z)
  have r := complex_affine a b v h e c
  exact ⟨r,fun z => centered_of_late a v h z r⟩

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedEndpoint -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

lemma affine_real (a : RealizesPair k p G) (d : Probe p G μ M)
    (l : Affine p G M ν) (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) :
    Tendsto (fun n => residual p G n (M n) (T n+1)) atTop (𝓝 (physical ν x)) := by
  have t := (Complex.continuous_re.tendsto _).comp (l x w T u)
  rw [Complex.ofReal_re] at t
  apply t.congr'
  filter_upwards [d.inside,eventually_inside (w:=id) tendsto_id (show 0 < x+1 by positivity)
    (u.add_const 1)] with n h r
  rw [Function.comp_apply,← complex_real a h r,Complex.ofReal_re]

def endpoint (F : ℕ → ℝ) (ν : FiniteMeasure Heat) := F 1 + 2*physical ν 1 - physical ν 2

theorem residual_anchor (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Probe p G μ M) (l : Affine p G M ν) :
    Tendsto (fun n => residual p G n (M n) 1) atTop (𝓝 (endpoint F ν)) := by
  have y := affine_real a d l zero_lt_one tendsto_const_nhds
  have z := affine_real a d l (by norm_num : (0:ℝ) < 2) tendsto_const_nhds
  apply (((b 1 one_pos).add (y.const_mul 2)).sub z).congr
  intro n
  have t := (residual_curve p G n (M n) (↑(0:ℕ))).trans (ClovDiff.on_integer p G n 0)
  rw [Nat.cast_zero,zero_add,Nat.zero_add] at t
  rw [← t,one_add_one_eq_two]
  ring

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedAnchor -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

theorem anchor_difference (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (l : Affine p G M ν) (z : LateBound p G M) :
    Tendsto (fun n => row p G n 1 - row p G n (M n)) atTop (𝓝 (endpoint F ν)) := by
  have y := (residual_anchor a b d l).add (slope_term a v d z zero_lt_one tendsto_const_nhds)
  rw [add_zero] at y
  apply y.congr
  intro n
  simp only [residual,sub_add_cancel,sample,row,Nat.cast_one]

theorem bounded_iff (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (l : Affine p G M ν) :
    Budget p G ↔ LateBound p G M := by
  refine ⟨late_bound a d,fun z => ?_⟩
  have h := anchor_difference a b v d l z
  obtain ⟨H,t⟩ := z
  refine ⟨H + (endpoint F ν+1),?_⟩
  filter_upwards [t,h.eventually (gt_mem_nhds (lt_add_one _))] with n w r
  linarith only [w,r]

theorem anchor_iff (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (l : Affine p G M ν) (V : ℝ) :
    Tendsto (fun n => row p G n 1) atTop (𝓝 (endpoint F ν + V)) ↔
    Tendsto (fun n => row p G n (M n)) atTop (𝓝 V) := by
  constructor
  · intro w
    have h := w.sub (anchor_difference a b v d l (late_bound a d (of_anchor ⟨_,w⟩)))
    simpa only [sub_sub_cancel,add_sub_cancel_left] using h
  intro w
  have z : LateBound p G M :=
    ⟨V+1,(w.eventually (gt_mem_nhds (lt_add_one V))).mono fun _ t => t.le⟩
  simpa only [sub_add_cancel] using (anchor_difference a b v d l z).add w

end YMCS.Marked.ConnectedPair
end

end

/- CloverConnectedVacuum -/
section
set_option autoImplicit false
noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology Classical NNReal ENNReal
namespace YMCS.Marked.ConnectedPair
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus OffsetYM EliminateDrift
open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

variable {x y K H : ℝ} {ν : FiniteMeasure Heat} {T : ℕ → ℝ}

theorem restore (a : RealizesPair k p G) (v : 0 < μ) (d : Probe p G μ M)
    (l : Affine p G M ν) {V : ℝ} (h : Tendsto (fun n => row p G n (M n)) atTop (𝓝 V))
    (w : 0 < x) (u : Tendsto T atTop (𝓝 x)) :
    Tendsto (fun n => covariance p G n (T n+1)) atTop (𝓝 ((physical ν x + V:ℝ):ℂ)) := by
  have z : LateBound p G M :=
    ⟨V+1,(h.eventually (gt_mem_nhds (lt_add_one V))).mono fun _ t => t.le⟩
  rw [Complex.ofReal_add]
  apply ((centered_of_late a v d z l x w T u).add h.ofReal).congr'
  filter_upwards [d.inside] with n r
  rw [row,(a.positive (room (show M n ≤ n+2 by omega))).2,sub_add_cancel]

theorem vacuum_value (a : RealizesPair k p G) (b : Curvatures p G F)
    (v : 0 < μ) (d : Probe p G μ M) (l : Affine p G M ν) (c : ClovDiff.Clean ν μ)
    {V : ℝ} (h : Tendsto (fun n => row p G n (M n)) atTop (𝓝 V)) :
    ∃ η : FiniteMeasure Heat,
      (∀ t : ℝ, 0 < t → physical η t = physical ν t + V) ∧
      (spectral η : Measure ℝ).real {0} = V ∧
      (spectral η : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
      Cutoff.Words.Reconstruct.Gap (TimeSector.model η) μ := by
  have z : Anchored p G := ⟨_,(anchor_iff a b v d l V).mpr h⟩
  obtain ⟨η,e,r,g,_⟩ := one_anchor_triple a b d.triple v z
  have y (t : ℝ) (w : 0 < t) : physical η t = physical ν t + V :=
    Complex.ofReal_injective (tendsto_nhds_unique (e t w _ tendsto_const_nhds)
      (restore a v d l h w tendsto_const_nhds))
  refine ⟨η,y,?_,r,g⟩
  have q := (decays c).add_const V
  rw [zero_add] at q
  apply tendsto_nhds_unique_of_eventuallyEq (spectral_laplace η).vacuum q
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t w
  exact y t w

end YMCS.Marked.ConnectedPair
end

end

/- ShellGluingMixed -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def front (e : (N 2).val = r+1+s+1) (U : Field N) : Interior N r :=
  left rfl (openAt (slices e U))

def back (e : (N 2).val = r+1+s+1) (U : Field N) : Interior N s :=
  mirror (right rfl (openAt (slices e U)))

theorem two_lengths (e : (N 2).val = r+1+s+1)
    (T : Gate (model p j h) I) (f : Mask (Interior N r)) (g : Mask (Interior N s)) :
    trace ((T.value (sides N) g)ᴴ * T.value (sides N) f) =
      ∫ U : Field N, charge β j l U * (f.f (front e U) : ℂ) * (g.f (back e U) : ℂ) ∂prior N := by
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) (r+1+s)) :=
    split_law e
  rw [← T.reverse_value,← T.join rfl,T.cyclic,← q.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (f.f (front e U) * g.f (back e U)) • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e,Complex.real_smul,Complex.ofReal_mul]
  ring

end YMCS.Marked.LengthChange
end

end

/- ShellGluingTrace -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def gram (A B : Mat I) := trace (Bᴴ * A)

lemma gram_bound (A B : Mat I) :
    ‖gram A B‖^2 ≤ (gram A A).re * (gram B B).re := by
  let D : Bool → Mat I := fun i => if i then B else A
  exact LinkRP.schwarz (A:=fun i k => gram (D i) (D k)) (gram_sum D) false true

theorem remove_bulk (A B C : Mat I) (x : ℝ) :
    ‖gram A B - (x:ℂ)*gram A C‖^2 ≤
    (gram A A).re * ((gram B B).re - x*(gram C B).re - x*(gram B C).re +
      x^2*(gram C C).re) := by
  have h := gram_bound A (B - (x:ℂ) • C)
  simp only [gram,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at h
  refine h.trans_eq ?_
  unfold gram
  ring

lemma gram_add (A : S → Mat I) (z : S → ℂ) (B : Mat I) :
    gram (∑ i, z i • A i) B = ∑ i, z i * gram (A i) B := by
  simp only [gram,Matrix.mul_sum,mul_smul_comm,trace_sum,trace_smul,smul_eq_mul]

lemma gram_full (A : S → Mat I) (z : S → ℂ) :
    gram (∑ i, z i • A i) (∑ i, z i • A i) =
      ∑ i, ∑ j, z i * conj (z j) * gram (A i) (A j) := by
  rw [gram_add]
  simp only [gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end YMCS.Marked.LengthChange
end

end

/- ShellGluingIntegral -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma front_meas (e : (N 2).val = r+1+s+1) : Measurable (front e) := by
  have t := (slices_cont e).measurable
  exact (show Measurable (fun a : Ribbon N (r+1+s) =>
    left (m:=r) (n:=s) rfl (openAt a)) by unfold left openAt; fun_prop).comp t

lemma charge_int (N : Shape) (β : ℝ) (j l : ℕ) :
    Integrable (charge β j l) (prior N) :=
  ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
    (dirac_continuous.matrix_det.pow l)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

def total (N : Shape) (β : ℝ) (j l : ℕ) :=
  ∫ U, charge β j l U ∂prior N

def entry (e : (N 2).val = r+1+s+1) (β : ℝ) (j l : ℕ) (f : Interior N r → ℂ) :=
  ∫ U, charge β j l U * f (front e U) ∂prior N

def normEntry (e : (N 2).val = r+1+r+1) (β : ℝ) (j l : ℕ) (f : Interior N r → ℂ) :=
  ∫ U, charge β j l U * f (early e U) * conj (f (late e U)) ∂prior N

def testMatrix (T : Gate (model p j h) I) (f : S → Mask (Interior N r)) (z : S → ℂ) :=
  ∑ i, z i • T.value (sides N) (f i)

def emptyMatrix (T : Gate (model p j h) I) (s : ℕ) :=
  T.value (sides N) (Mask.empty : Mask (Interior N s))

end YMCS.Marked.LengthChange
end

end

/- ShellGluingRead -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma symmetry (A B : Mat I) : (gram A B).re = (gram B A).re := by
  have t := LinkRP.adjoint_entry
    (A:=fun i k => gram (![A,B] i) (![A,B] k)) (gram_sum ![A,B]) 0 1
  change gram B A = conj (gram A B) at t
  rw [t,Complex.conj_re]

lemma total_eq (e : (N 2).val = r+1+s+1) (T : Gate (model p j h) I) :
    gram (emptyMatrix T r) (emptyMatrix T s) = total N β j l := by
  simpa only [gram,total,emptyMatrix,Mask.empty,Complex.ofReal_one,mul_one] using
    two_lengths e T Mask.empty Mask.empty

lemma norm_eq (e : (N 2).val = r+1+r+1) (T : Gate (model p j h) I)
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    gram (testMatrix T f z) (testMatrix T f z) = normEntry e β j l (mixture f z) := by
  unfold testMatrix normEntry
  rw [gram_full,combined (charge_int _ _ _ _) (early_meas e) (late_meas e)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (mixed e T _ _)

lemma entry_eq (e : (N 2).val = r+1+s+1) (T : Gate (model p j h) I)
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    gram (testMatrix T f z) (emptyMatrix T s) = entry e β j l (mixture f z) := by
  unfold testMatrix entry
  rw [gram_add]
  simp only [mixture,Finset.mul_sum]
  simp_rw [mul_left_comm (charge β j l _) (z _)]
  rw [integral_finsetSum _ (fun i _ =>
    (integrates (charge_int _ _ _ _) (front_meas e) (f i)).const_mul (z i))]
  refine sum_congr rfl fun i _ => ?_
  have t := two_lengths e T (f i) Mask.empty
  simp only [Mask.empty,Complex.ofReal_one,mul_one] at t
  rw [gram,emptyMatrix,Mask.empty,t,integral_const_mul]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingThree -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

abbrev rect (a b r s : ℕ) := dim (r+1+s+1) a b

lemma count (a b r s : ℕ) : (rect a b r s 2).val = r+1+s+1 := height _ _ (by omega)

abbrev Port (a b r : ℕ) := Interior (dim 1 a b) r

set_option maxHeartbeats 800000 in
theorem polynomial_bound_three (v : 0 ≤ β) (j l a b r s : ℕ)
    (f : S → Mask (Port a b r)) (z : S → ℂ) (x : ℝ) :
    ‖entry (count a b r s) β j l (mixture f z) -
      (x:ℂ)*entry (count a b r r) β j l (mixture f z)‖^2 ≤
    (normEntry (count a b r r) β j l (mixture f z)).re *
      ((total (rect a b s s) β j l).re - x*(total (rect a b r s) β j l).re -
        x*(total (rect a b r s) β j l).re + x^2*(total (rect a b r r) β j l).re) := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  erw [← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z,
    ← entry_eq (N:=rect a b r s) (F:=F) (j:=j) (count a b r s) (p:=v) (h:=h) T f z,
    ← entry_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z,
    ← total_eq (N:=rect a b r s) (F:=F) (j:=j) (count a b r s) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b s s) (F:=F) (j:=j) (count a b s s) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T]
  have u := remove_bulk (testMatrix T f z) (emptyMatrix T s) (emptyMatrix T r) x
  rw [symmetry (emptyMatrix T s) (emptyMatrix T r)] at u
  exact u

end YMCS.Marked.LengthChange
end

end

/- ShellGluingLimit -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def rawEntry (e : (N 2).val = r+1+s+1) (β : ℝ) (l : ℕ) (f : Interior N r → ℂ) :=
  ∫ U : Field N, density β l U * f (front e U) ∂prior N

def rawNorm (e : (N 2).val = r+1+r+1) (β : ℝ) (l : ℕ) (f : Interior N r → ℂ) :=
  ∫ U : Field N, density β l U * f (early e U) * conj (f (late e U)) ∂prior N

lemma entry_limit (v : 0 ≤ β) (l : ℕ) (e : (N 2).val = r+1+s+1)
    {f : Interior N r → ℂ} {c : ℝ} (m : Measurable f) (w : ∀ x, ‖f x‖ ≤ c) :
    Tendsto (fun j => entry e β j l f) atTop (𝓝 (rawEntry e β l f)) := by
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ l‖ * c)
  · intro j
    have g : Continuous (charge (N:=N) β j l) :=
      ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow l))
    exact (g.measurable.mul (m.comp (front_meas e))).aestronglyMeasurable
  · exact ((dirac_continuous.matrix_det.pow l).norm.mul_const c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [charge,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos v j U).le]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
      (w _) (norm_nonneg _) (norm_nonneg _)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _

end YMCS.Marked.LengthChange
end

end

/- ShellGluingSigned -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def mass (β : ℝ) (l a b r s : ℕ) := (Z (rect a b r s) β l).re

theorem signed_three (v : 0 ≤ β) (l a b r s : ℕ) (f : Port a b r → ℂ)
    (m : Measurable f) {c : ℝ} (u : 0 < c) (w : ∀ z, ‖f z‖ ≤ c) (x : ℝ) :
    ‖rawEntry (count a b r s) β l f - (x:ℂ)*rawEntry (count a b r r) β l f‖^2 ≤
    (rawNorm (count a b r r) β l f).re *
      (mass β l a b s s - x*mass β l a b r s -
        x*mass β l a b r s + x^2*mass β l a b r r) := by
  have t (i q : ℕ) : Tendsto (fun j => (total (rect a b i q) β j l).re)
      atTop (𝓝 (mass β l a b i q)) :=
    (Complex.continuous_re.tendsto _).comp (charge_limit v _ _)
  have o : Tendsto (fun j => (normEntry (count a b r r) β j l f).re) atTop
      (𝓝 (rawNorm (count a b r r) β l f).re) :=
    (Complex.continuous_re.tendsto _).comp (gram_limit (cuts (count a b r r)) v l m w)
  apply le_of_tendsto_of_tendsto
    ((((entry_limit v l (count a b r s) m w).sub
      ((entry_limit v l (count a b r r) m w).const_mul (x:ℂ))).norm).pow 2)
    (o.mul ((((t s s).sub ((t r s).const_mul x)).sub ((t r s).const_mul x)).add
      ((t r r).const_mul (x^2))))
  obtain ⟨g,z,rfl⟩ := separate u m w
  exact .of_forall fun j => polynomial_bound_three v j l a b r s g z x

end YMCS.Marked.LengthChange
end

end

/- ShellGluingDivision -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma divide_cost {A B X : ℝ} {u v w : ℂ} (pa : 0 < A) (px : 0 < X)
    (h : ‖u - ((X/A:ℝ):ℂ)*v‖^2 ≤ w.re * (B - (X/A)*X - (X/A)*X + (X/A)^2*A)) :
    ‖u/(X:ℂ) - v/(A:ℂ)‖^2 ≤ (w/(A:ℂ)).re * (A*B/X^2 - 1) := by
  have e : u/(X:ℂ) - v/(A:ℂ) = (u - ((X/A:ℝ):ℂ)*v)/(X:ℂ) := by
    have t : (A:ℂ) ≠ 0 := by exact_mod_cast pa.ne'
    have y : (X:ℂ) ≠ 0 := by exact_mod_cast px.ne'
    rw [Complex.ofReal_div]
    field_simp
  rw [e,norm_div,Complex.norm_real,Real.norm_of_nonneg px.le,div_pow,Complex.div_ofReal_re]
  refine (div_le_div_of_nonneg_right h (sq_nonneg X)).trans_eq ?_
  field_simp
  ring

def avg (e : (N 2).val = r+1+s+1) (β : ℝ) (l : ℕ) (f : Interior N r → ℂ) :=
  expectation β (l:ℤ) (fun U => f (front e U))

def square (e : (N 2).val = r+1+r+1) (β : ℝ) (l : ℕ) (f : Interior N r → ℂ) :=
  (expectation β (l:ℤ) (fun U => f (early e U) * conj (f (late e U)))).re

def price (β : ℝ) (l a b r s : ℕ) :=
  mass β l a b r r * mass β l a b s s / (mass β l a b r s)^2 - 1

end YMCS.Marked.LengthChange
end

end

/- ShellGluingEstimate -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma averaged (v : 0 ≤ β) (l a b r s : ℕ) (f : Port a b r → ℂ) :
    avg (count a b r s) β l f =
      rawEntry (count a b r s) β l f / (mass β l a b r s : ℂ) := by
  rw [avg,expectation,(strict_trace _ v _).1]
  rfl

lemma squared (v : 0 ≤ β) (l a b r : ℕ) (f : Port a b r → ℂ) :
    square (count a b r r) β l f =
      (rawNorm (count a b r r) β l f / (mass β l a b r r : ℂ)).re := by
  rw [square,expectation,(strict_trace _ v _).1,rawNorm]
  simp only [mul_assoc,mass]

theorem change_bound (v : 0 ≤ β) (l a b r s : ℕ) (f : Port a b r → ℂ) (c : Continuous f) :
    ‖avg (count a b r s) β l f - avg (count a b r r) β l f‖^2 ≤
      square (count a b r r) β l f * price β l a b r s := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  rw [averaged v,averaged v,squared v,price]
  exact divide_cost (strict_trace _ v _).2 (strict_trace _ v _).2
    (signed_three v l a b r s f c.measurable u z _)

end YMCS.Marked.LengthChange
end

end

/- ShellGluingTransport -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

def Match (x : Site (rect a b r r)) (y : Site (rect a b r s)) :=
  x 0 = y 0 ∧ x 1 = y 1 ∧ (x 2).val = (y 2).val

lemma matched_site (w : Match x y) {j : Fin (r+1+s+1)} (h : j.val = (x 2).val) :
    point (count a b r s) ((x 0,x 1),j) = y := by
  funext i
  fin_cases i
  · exact w.1
  · exact w.2.1
  apply ZMod.val_injective
  exact (clock_val (count a b r s) j).trans (h.trans w.2.2)

lemma read_link (w : Match x y) (g : (x 2).val < r)
    (U : Field (rect a b r s)) (i : Axis) :
    fill (N:=rect a b r r) (front (N:=rect a b r s) (count a b r s) U) (x,i) = U (y,i) := by
  cases i using Fin.lastCases
  · simp only [fill,Fin.lastCases_last,dif_pos g]
    let j : Fin (r+1+s+1) := ⟨(x 2).val,by omega⟩
    change U (point (count a b r s) ((x 0,x 1),j),2) = U (y,2)
    rw [matched_site w rfl]
  rename_i t
  have q : (x 2).val < r+1 := by omega
  simp only [fill,Fin.lastCases_castSucc,dif_pos q]
  let j : Fin (r+1+s+1) := ⟨(x 2).val,by omega⟩
  change U (point (count a b r s) ((x 0,x 1),j),t.castSucc) = U (y,t.castSucc)
  rw [matched_site w rfl]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingStep -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

lemma time_step {x : Site N} (a : 1 ≤ (x 2).val) (b : (x 2).val+1 < (N 2).val)
    (j : Bool) : (moveTo x 2 j 2).val = if j then (x 2).val-1 else (x 2).val+1 := by
  have y : x 2 - 1 = ↑((x 2).val - 1 : ℕ) := by
    rw [Nat.cast_sub a,ZMod.natCast_zmod_val,Nat.cast_one]
  cases j
  · simp [moveTo,Torus.step,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt b,
      Nat.mod_eq_of_lt (show 1 < (N 2).val by omega)]
  simp [moveTo,y,ZMod.val_natCast_of_lt (show (x 2).val - 1 < (N 2).val by omega)]

lemma matched_step (w : Match x y) (g : margin r (d+1) x) (i : Axis) (j : Bool) :
    Match (moveTo x i j) (moveTo y i j) := by
  obtain ⟨f,h,t⟩ := w
  unfold margin at g
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> cases j <;> simp [moveTo,Torus.step,f] <;> rfl
  · fin_cases i <;> cases j <;> simp [moveTo,Torus.step,h] <;> rfl
  by_cases e : i = 2
  · subst i
    have u := count a b r r
    have v := count a b r s
    rw [time_step (by omega) (by omega),
      time_step (by omega) (by omega),t]
  cases j <;> simp [moveTo,Torus.step,Pi.single_eq_of_ne (Ne.symm e),t]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingClover -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

def shortField (U : Field (rect a b r s)) : Field (rect a b r r) :=
  fill (N:=rect a b r r) (front (N:=rect a b r s) (count a b r s) U)

lemma same_bond (w : Match x y) (g : margin r 1 x)
    (U : Field (rect a b r s)) (i : Axis) (t : Bool) :
    Half.link (shortField U) x i t = Half.link U y i t := by
  cases t
  · exact read_link w (by unfold margin at g;omega) U i
  exact congrArg Inv.inv (read_link (matched_step (d:=0) w g i true)
    (shift_margin (count a b r r) (l:=0) g i true).2 U i)

lemma same_loop (w : Match x y) (g : margin r 2 x)
    (U : Field (rect a b r s)) (i j : Axis) (t v : Bool) :
    leaf (shortField U) x i j t v = leaf U y i j t v := by
  have q : margin r 1 x := by unfold margin at *; omega
  rw [oriented,oriented,loopAt,loopAt,same_bond w q,
    same_bond (matched_step w g i t) (shift_margin (count a b r r) g i t),
    same_bond (matched_step w g j v) (shift_margin (count a b r r) g j v),same_bond w q]

theorem same_clover (w : Match x y) (g : margin r 2 x)
    (U : Field (rect a b r s)) (p : Label) :
    Y β (shortField U) x p = Y β U y p := by
  simp only [Y,clover,same_loop w g]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingMean -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

def test (u β : ℝ) (l : ℕ) (q : Label) (x : Site (rect a b r r)) (V : Port a b r) :=
  localQ u β l q x (fill V)

lemma test_cont (u β : ℝ) (l : ℕ) (q : Label) (x : Site (rect a b r r)) :
    Continuous (test u β l q x) := (local_cont _ _ _ _ x).comp fill_cont

lemma nz (v : 0 ≤ β) (k : ℤ) (N : Shape) : Z N β k ≠ 0 := by
  intro e
  have z := (strict_trace N v k).2
  rw [e,Complex.zero_re] at z
  exact lt_irrefl _ z

lemma shifted_center (v : 0 ≤ β) (u : ℝ) (k : ℤ) (q : Label) (z : Site N) (C : ℂ) :
    expectation β k (fun U => (Y β U z q - C)/(u:ℂ)^3) =
      (target β k q z - C)/(u:ℂ)^3 := by
  have hy : Integrable (fun U : Field N => density β k U * Y β U z q) (prior N) :=
    ((density_continuous _ _).mul (Y_continuous β z _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [expectation,← mul_div_assoc,mul_sub]
  rw [integral_div,integral_sub hy ((density_integrable _ _).mul_const _),
    integral_mul_const,show (∫ U, density β k U ∂prior N) = Z N β k from rfl,
    div_right_comm,sub_div,mul_div_cancel_left₀ _ (nz v k N)]
  rfl

lemma read_change (v : 0 ≤ β) (w : Match x y) (g : margin r 2 x)
    (u : ℝ) (l : ℕ) (q : Label) :
    avg (count a b r s) β l (test u β l q x) =
      (target β l q y - target β l q x)/(u:ℂ)^3 := by
  rw [avg,← shifted_center v]
  refine congrArg (expectation β l) (funext fun U => ?_)
  exact congrArg (fun z => (z - target β l q x)/(u:ℂ)^3) (same_clover w g U q)

end YMCS.Marked.LengthChange
end

end

/- ShellGluingDiagonal -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

def reflected (u β : ℝ) (l : ℕ) (q : Label) (x : Site N) :=
  (expectation β (l:ℤ) (fun U => localQ u β l q x U *
    (parity 2 q * localQ u β l q (reflectSite x) U))).re

lemma on_square (g : margin r 2 x) (u β : ℝ) (l : ℕ) (q : Label) :
    square (count a b r r) β l (test u β l q x) = reflected u β l q x := by
  unfold square reflected
  refine congrArg Complex.re (congrArg (expectation _ _) (funext fun U => ?_))
  simp only [test,← patch_reflection (count a b r r),local_patch (count a b r r) _ _ _ _ x g,
    local_real,local_reflected,map_mul,conj_parity]

def change (u β : ℝ) (l : ℕ) (q : Label) (N M : Shape) :=
  (target β l q (0 : Site M) - target β l q (0 : Site N))/(u:ℂ)^3

theorem diagonal (v : 0 ≤ β) (w : Match x y) (g : margin r 2 x)
    (u : ℝ) (l : ℕ) (q : Label) :
    ‖change u β l q (rect a b r r) (rect a b r s)‖^2 ≤
      reflected u β l q x * price β l a b r s := by
  have e := change_bound v l a b r s (test u β l q x) (test_cont _ _ _ _ _)
  have h : Match x x := ⟨rfl,rfl,rfl⟩
  erw [on_square g,read_change v w g,read_change v h g,sub_self,zero_div,sub_zero,
    target_const _ _ _ y 0,target_const _ _ _ x 0] at e
  exact e

end YMCS.Marked.LengthChange
end

end

/- ShellGluingRatio -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

lemma volume (a b n : ℕ) (h : 0 < n) :
    Vacuum.Forest.count (dim n a b) = n * Vacuum.Forest.count (dim 1 a b) := by
  simpa only [mul_one] using ShortTrace.dim_size a b one_pos h

def side (r s : ℕ) := r+1+s+1

lemma pressure_cancel (Q : Mesh 1) (l a b r s : ℕ) :
    Stress.panel Q l (side r r) a b + Stress.panel Q l (side s s) a b -
      2*Stress.panel Q l (side r s) a b =
    Real.log (mass (beta 1 Q.a) l a b r r) + Real.log (mass (beta 1 Q.a) l a b s s) -
      2*Real.log (mass (beta 1 Q.a) l a b r s) := by
  simp only [Stress.panel,ShortTrace.normalized,side,mass,rect]
  rw [volume _ _ _ (by omega),volume a b (s+1+s+1) (by omega),
    volume a b (r+1+s+1) (by omega)]
  push_cast
  ring

lemma price_eq (Q : Mesh 1) (l a b r s : ℕ) :
    price (beta 1 Q.a) l a b r s =
    Real.exp (Stress.panel Q l (side r r) a b + Stress.panel Q l (side s s) a b -
      2*Stress.panel Q l (side r s) a b) - 1 := by
  have e (i j) : 0 < mass (beta 1 Q.a) l a b i j := (strict_trace _ (beta_pos Q).le _).2
  rw [pressure_cancel,Real.exp_sub,Real.exp_add,two_mul,Real.exp_add,
    Real.exp_log (e _ _),Real.exp_log (e _ _),Real.exp_log (e _ _),price,sq]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingFactor -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

def factor (P : Period → ℝ) (X Y H K : ℝ) :=
  Real.exp (Stress.rect P H X Y + Stress.rect P K X Y -
    2*Stress.rect P ((H+K)/2) X Y) - 1

lemma middle_size (h : Stress.tracks (fun i => (D i).a) G (fun i => side (R i) (R i)) H)
    (k : Stress.tracks (fun i => (D i).a) G (fun i => side (V i) (V i)) K) :
    Stress.tracks (fun i => (D i).a) G (fun i => side (R i) (V i)) ((H+K)/2) := by
  unfold Stress.tracks at *
  refine ((h.add k).div_const 2).congr fun i => ?_
  unfold side
  push_cast
  ring

theorem factor_limit (f : Replicas.Profile l P)
    (u : Tendsto (fun i => (D i).a) G (𝓝 0))
    (x : 0 < X) (y : 0 < Y) (h : 0 < H) (k : 0 < K)
    (b : Stress.tracks (fun i => (D i).a) G A X)
    (c : Stress.tracks (fun i => (D i).a) G B Y)
    (e : Stress.tracks (fun i => (D i).a) G (fun i => side (R i) (R i)) H)
    (z : Stress.tracks (fun i => (D i).a) G (fun i => side (V i) (V i)) K) :
    Tendsto (fun i => price (beta 1 (D i).a) l (A i) (B i) (R i) (V i)) G
      (𝓝 (factor P X Y H K)) := by
  have t := Stress.panel_limit (Q:=D) (M:=A) (J:=B) f u x y b c
  have g := ((t H h _ e).add (t K k _ z)).sub
    ((t _ (show 0 < (H+K)/2 by positivity) _ (middle_size e z)).const_mul 2)
  exact ((g.rexp).sub_const 1).congr fun i => (price_eq _ _ _ _ _ _).symm

lemma factor_zero (P : Period → ℝ) (X Y H : ℝ) : factor P X Y H H = 0 := by
  rw [factor,add_self_div_two,two_mul,sub_self,Real.exp_zero,sub_self]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingQuarter -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

def halfSite : Axis → ℝ := fun _ => 1/4

def samplePair (w : Mesh 1) (x : Site w.sides) (t : Axis → ℤ) : Observation 1 2 :=
  ⟨w,![x,reflectSite x],fun _ => t⟩

def testPoint (L : Period) : Samples 2 := (L,![halfSite,turn halfSite])

lemma pair_separated (hL : L ∈ sizes) : testPoint L ∈ separated 2 := by
  refine ⟨hL,?_⟩
  intro i j h
  have f : 0 < halfSite 2 ∧ halfSite 2 < 1/2 := by norm_num [halfSite]
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact ⟨2,half_gap f f⟩
  · refine ⟨2,fun u e => half_gap f f (-u) ?_⟩
    rw [Int.cast_neg,← e,neg_sub]
    rfl
  · exact (h rfl).elim

lemma pair_norm (w : Mesh 1) (x : Site w.sides) (t : Axis → ℤ) (l : ℕ) (q : Label) :
    |reflected w.a (beta 1 w.a) l q x| ≤
      ‖localRead l (fun _ => q) (samplePair w x t)‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [localRead,prodMean,Fin.prod_univ_two,samplePair,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp_rw [mul_left_comm _ (parity 2 q) _,factor_out,norm_mul]
  have h : ‖parity 2 q‖ = 1 := by unfold parity;split <;> simp
  rw [h,one_mul]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingSpacing -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

abbrev base (L : Period) := approach (thermalNode (R:=1)) L

lemma fine_mesh (h : L ∈ sizes) (d : 0 < δ) :
    ∀ᶠ Q in base L, ∀ i, 1 < ((Q.sides i).val:ℝ) * δ := by
  have t : Tendsto (thermalNode (R:=1)) (base L) (𝓝 (0,L)) := tendsto_comap
  rw [eventually_all]
  intro i
  have a := ((tendsto_pi_nhds.mp t.snd_nhds i).mul_const δ).sub t.fst_nhds
  filter_upwards [a.eventually (lt_mem_nhds (show 0 < L i * δ - 0 by
    simpa using mul_pos (h i) d))] with Q e
  apply lt_of_mul_lt_mul_left _ Q.pos.le
  rw [mul_one,← mul_assoc]
  exact sub_pos.mp e

lemma close_pair (d : 0 < δ) (w : Mesh 1) (e : (w.sides 2).val = r+1+r+1)
    (c : dist (thermalNode w) (0,L) < δ)
    (h : ∀ i, 1 < ((w.sides i).val:ℝ) * min (δ/4) (1/100)) :
    ∃ (x : Site w.sides) (v : Axis → ℤ), margin r 2 x ∧
      dist (fieldNode (samplePair w x v)) (0,testPoint L) < δ := by
  have b : 0 < min (δ/4) (1/100) := by positivity
  obtain ⟨x,v,g,hx,hy⟩ := approximate b e h halfSite (by
    have := min_le_right (δ/4) (1/100)
    unfold halfSite
    constructor <;> linarith)
  refine ⟨x,v,g,?_⟩
  rw [thermalNode,Prod.dist_eq,max_lt_iff] at c
  rw [fieldNode,Prod.dist_eq]
  refine max_lt c.1 ?_
  rw [Prod.dist_eq]
  refine max_lt c.2 ((dist_pi_lt_iff d).mpr ?_)
  have := min_le_left (δ/4) (1/100)
  intro i
  fin_cases i
  · exact hx.trans (by linarith)
  exact hy.trans (by linarith)

end YMCS.Marked.LengthChange
end

end

/- ShellGluingControl -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

def PairBound (l : ℕ) :=
  ∀ L ∈ sizes, ∀ q : Label, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q in base L, ∀ r, (Q.sides 2).val = r+1+r+1 →
      ∃ x : Site Q.sides, margin r 2 x ∧ |reflected Q.a (beta 1 Q.a) l q x| ≤ C

theorem pair_control (h : SeparatedProducts l) : PairBound l := by
  intro L hL q
  obtain ⟨z,t⟩ := h 2 le_rfl (fun _ => q) (testPoint L) (pair_separated hL)
  refine ⟨‖z‖+1,by positivity,?_⟩
  have hs := eventually_comap.mp (t.eventually
    (Metric.ball_mem_nhds z one_pos))
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp hs
  have u : Tendsto (thermalNode (R:=1)) (base L) (𝓝 (0,L)) := tendsto_comap
  filter_upwards [u.eventually (Metric.ball_mem_nhds _ d),
    fine_mesh hL (show 0 < min (δ/4) (1/100) by positivity)] with Q e a
  intro r f
  obtain ⟨x,v,g,m⟩ := close_pair d Q f e a
  refine ⟨x,g,(pair_norm Q x v l q).trans ?_⟩
  have c : dist (localRead l (fun _ => q) (samplePair Q x v)) z < 1 :=
    (b (Metric.mem_ball.mpr m)) (samplePair Q x v) rfl
  rw [dist_eq_norm] at c
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans c.le))

lemma can_match (g : margin r 2 x) (s : ℕ) :
    ∃ y : Site (rect a b r s), Match x y := by
  let j : Fin (r+1+s+1) := ⟨(x 2).val,by unfold margin at g; omega⟩
  exact ⟨point (count a b r s) ((x 0,x 1),j),rfl,rfl,(clock_val (count a b r s) j).symm⟩

end YMCS.Marked.LengthChange
end

end

/- ShellGluingArms -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)

def meanAt (l : ℕ) (q : Label) (i : ι) :=
  target (beta 1 (D i).a) l q (0 : Site (dim (T.len i) (M.len i) (E.len i)))

def delta (l : ℕ) (q : Label) (i : ι) :=
  (meanAt U M E l q i - meanAt T M E l q i)/((D i).a:ℂ)^3

set_option maxHeartbeats 600000 in
lemma even_bound (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) (w : ∀ i, T.len i = side (R i) (R i))
    (t : ∀ᶠ i in G, U.len i = side (R i) (V i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in G,
      ‖delta T U M E l q i‖^2 ≤ C *
        |price (beta 1 (D i).a) l (M.len i) (E.len i) (R i) (V i)| := by
  obtain ⟨C,c,p⟩ := f _ (rect_pos T M E) q
  refine ⟨C,c,?_⟩
  filter_upwards [(rect_limit T M E z).eventually p,t] with i h e
  dsimp only [rectangle] at h
  rw [w i] at h
  obtain ⟨x,g,b⟩ := h (R i) (count _ _ _ _)
  obtain ⟨y,m⟩ := can_match (a:=M.len i) (b:=E.len i) (r:=R i) (x:=x) g (V i)
  have u : 0 ≤ beta 1 (D i).a := by have := (D i).pos; unfold beta; positivity
  unfold delta meanAt
  rw [w i,e]
  exact (diagonal (a:=M.len i) (b:=E.len i) (r:=R i) (s:=V i) u m g (D i).a l q).trans ((le_abs_self _).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right b (abs_nonneg _))))

end YMCS.Marked.LengthChange
end

end

/- ShellGluingConjugate -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)

def complement (R : ι → ℕ) (i : ι) := U.len i - (R i + 2)

lemma complement_fits (w : ∀ i, T.len i = side (R i) (R i))
    (h : T.size < 2 * U.size) :
    ∀ᶠ i in G, U.len i = side (R i) (complement U R i) := by
  filter_upwards [T.reaches.eventually_lt (U.reaches.const_mul 2) h] with i g
  have e : T.len i < 2 * U.len i := by
    have : ((T.len i):ℝ) < ↑(2 * U.len i : ℕ) := by
      apply lt_of_mul_lt_mul_left _ (D i).pos.le
      push_cast
      exact g.trans_eq (by ring)
    exact_mod_cast this
  specialize w i
  unfold side at w
  unfold complement side
  omega

lemma twice_size (w : ∀ i, T.len i = side (R i) (R i))
    (t : ∀ᶠ i in G, U.len i = side (R i) (V i)) :
    Stress.tracks (fun i => (D i).a) G (fun i => side (V i) (V i))
      (2*U.size - T.size) := by
  refine ((U.reaches.const_mul 2).sub T.reaches).congr' ?_
  filter_upwards [t] with i g
  simp only [g,w,side,Nat.cast_add,Nat.cast_one]
  ring

end YMCS.Marked.LengthChange
end

end

/- ShellGluingModulus -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)

theorem modulus (f : PairBound l) (p : Replicas.Profile l P)
    (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) (w : ∀ i, T.len i = side (R i) (R i))
    (h : T.size < 2*U.size) :
    ∃ (C : ℝ) (v : ι → ℝ), 0 < C ∧
      Tendsto v G (𝓝 (C * |factor P M.size E.size T.size (2*U.size-T.size)|)) ∧
      ∀ᶠ i in G, ‖delta T U M E l q i‖^2 ≤ v i := by
  have t := complement_fits T U w h
  obtain ⟨C,c,e⟩ := even_bound T U M E f z q w t
  have a : Stress.tracks (fun i => (D i).a) G (fun i => side (R i) (R i)) T.size :=
    T.reaches.congr fun i => by rw [w i]
  have b := factor_limit (A:=M.len) (B:=E.len) p z M.pos E.pos T.pos
    (sub_pos.mpr h) M.reaches E.reaches a (twice_size T U w t)
  exact ⟨C,_,c,b.abs.const_mul C,e⟩

end YMCS.Marked.LengthChange
end

end

/- ShellGluingBounded -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)

def bounded {α : Type*} [NormedAddCommGroup α] (G : Filter ι) (f : ι → α) :=
  ∃ C : ℝ, ∀ᶠ i in G, ‖f i‖ ≤ C

theorem even_bounded (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) (w : ∀ i, T.len i = side (R i) (R i)) (h : T.size < 2*U.size) :
    bounded G (delta T U M E l q) := by
  obtain ⟨P,_,p⟩ := Stress.actual l
  obtain ⟨C,v,_,t,g⟩ := modulus T U M E f p z q w h
  refine ⟨Real.sqrt (C * |factor P M.size E.size T.size (2*U.size-T.size)| + 1),?_⟩
  filter_upwards [g,t.eventually (gt_mem_nhds (lt_add_one _))] with i a b
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (a.trans b.le))).mpr (a.trans b.le)

theorem even_zero (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) (w : ∀ i, T.len i = side (R i) (R i)) (h : T.size = U.size) :
    Tendsto (delta T U M E l q) G (𝓝 0) := by
  obtain ⟨P,_,p⟩ := Stress.actual l
  obtain ⟨C,v,_,t,g⟩ := modulus T U M E f p z q w (by linarith [T.pos])
  rw [show 2*U.size-T.size = T.size by linarith,factor_zero,abs_zero,mul_zero] at t
  have b := t.sqrt
  rw [Real.sqrt_zero] at b
  exact squeeze_zero_norm' (g.mono fun i a =>
    (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans a)).mpr a) b

end YMCS.Marked.LengthChange
end

end

/- ShellGluingRounded -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}

def cut (u a : ℝ) := ⌊(u/2) / a⌋₊
def slots (u a : ℝ) := side (cut u a) (cut u a)

def regular (z : Tendsto (fun i => (D i).a) G (𝓝 0)) (h : 0 < H) : Arm D G :=
  ⟨fun i => slots H (D i).a,fun i => by unfold slots side; omega,H,h,by
    have b := (block_length (r:=D) z (half_pos h)).const_mul 2
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at b
    refine b.congr fun i => ?_
    simp only [Shell.blocks,slots,side,cut,Nat.cast_add,Nat.cast_one]
    ring⟩

lemma delta_split (W : Arm D G) (l : ℕ) (q : Label) :
    delta T U M E l q = delta W U M E l q - delta W T M E l q := by
  funext i
  simp only [Pi.sub_apply,delta,← sub_div,sub_sub_sub_cancel_right]

theorem equal_length (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) (h : T.size = U.size) :
    Tendsto (delta T U M E l q) G (𝓝 0) := by
  let W := regular z T.pos
  have w : ∀ i, W.len i = side (cut T.size (D i).a) (cut T.size (D i).a) := fun _ => rfl
  rw [delta_split T U M E W]
  have t :=
    (even_zero W U M E f z q w h).sub (even_zero W T M E f z q w rfl)
  rw [sub_zero] at t
  exact t

end YMCS.Marked.LengthChange
end

end

/- ShellGluingAllLengths -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}

variable {F₁ F₂ : ι → ℂ}

lemma bounded.sub (a : bounded G F₁) (b : bounded G F₂) : bounded G (F₁ - F₂) := by
  obtain ⟨C,h⟩ := a
  obtain ⟨B,g⟩ := b
  exact ⟨C+B,(h.and g).mono fun i e => (norm_sub_le _ _).trans (add_le_add e.1 e.2)⟩

lemma bounded.add (a : bounded G F₁) (b : bounded G F₂) : bounded G (F₁ + F₂) := by
  obtain ⟨C,h⟩ := a
  obtain ⟨B,g⟩ := b
  exact ⟨C+B,(h.and g).mono fun i e => (norm_add_le _ _).trans (add_le_add e.1 e.2)⟩

theorem all_lengths (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (q : Label) : bounded G (delta T U M E l q) := by
  let W := regular z (lt_min T.pos U.pos)
  have w : ∀ i, W.len i =
      side (cut W.size (D i).a) (cut W.size (D i).a) := fun _ => rfl
  have b : W.size ≤ T.size := min_le_left _ _
  have c : W.size ≤ U.size := min_le_right _ _
  rw [delta_split T U M E W]
  exact (even_bounded W U M E f z q w (by linarith [U.pos])).sub
    (even_bounded W T M E f z q w (by linarith [T.pos]))

end YMCS.Marked.LengthChange
end

end

/- ShellGluingTriple -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)

def drift (l : ℕ) (i : ι) :=
  (meanAt U J₁ J₂ l (diag 0) i - meanAt T M E l (diag 0) i)/((D i).a:ℂ)^3

lemma rotate (l : ℕ) (j : Axis) (i : ι) :
    meanAt T M E l (diag (cyc j)) i = meanAt M E T l (diag j) i := by
  unfold meanAt
  have e := diag_cycle (N:=dim (T.len i) (M.len i) (E.len i)) (beta 1 (D i).a) l j
  rw [cycle_dimension] at e
  exact e.symm

lemma split_three (l : ℕ) :
    drift T U M E J₁ J₂ l = delta T U M E l (diag 0) +
      delta M J₁ E U l (diag 2) + delta E J₂ U J₁ l (diag 1) := by
  funext i
  have h (A B C : Arm D G) : meanAt A B C l (diag 0) i =
      meanAt B C A l (diag 2) i := rotate A B C l 2 i
  have k (A B C : Arm D G) : meanAt A B C l (diag 2) i =
      meanAt B C A l (diag 1) i := rotate A B C l 1 i
  simp only [Pi.add_apply,drift,delta,h,k]
  ring

theorem all_boxes (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0)) :
    bounded G (drift T U M E J₁ J₂ l) := by
  rw [split_three]
  exact ((all_lengths T U M E f z _).add (all_lengths M J₁ E U f z _)).add
    (all_lengths E J₂ U J₁ f z _)

theorem same_box (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (t : T.size = U.size) (m : M.size = J₁.size) (e : E.size = J₂.size) :
    Tendsto (drift T U M E J₁ J₂ l) G (𝓝 0) := by
  rw [split_three]
  have b := ((equal_length T U M E f z (diag 0) t).add
    (equal_length M J₁ E U f z (diag 2) m)).add (equal_length E J₂ U J₁ f z (diag 1) e)
  rw [add_zero,add_zero] at b
  exact b

end YMCS.Marked.LengthChange
end

end

/- ShellGluingReference -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)

abbrev unitBox : Period := fun _ => 1

lemma original (h : L ∈ sizes) (l : ℕ) (w : Mesh 1) :
    drift (referenceArm L) (physicalArm h 2) (referenceArm L) (referenceArm L)
      (physicalArm h 0) (physicalArm h 1) l w = (firstReal l w:ℂ) := by
  rw [first_real]
  unfold drift
  change (armMean (physicalArm h 2) (physicalArm h 0) (physicalArm h 1) l (diag 0) w -
    armMean (referenceArm L) (referenceArm L) (referenceArm L) l (diag 0) w) /
    (w.a:ℂ)^3 = _
  rw [original_arm,reference_arm]
  rfl

theorem first_bounded (f : PairBound l) (h : L ∈ sizes) :
    bounded (base L) (firstReal l) := by
  obtain ⟨C,v⟩ := all_boxes (referenceArm L) (physicalArm h 2) (referenceArm L)
    (referenceArm L) (physicalArm h 0) (physicalArm h 1) f (spacing L)
  refine ⟨C,?_⟩
  filter_upwards [v] with w b
  rwa [original,Complex.norm_real] at b

theorem unit_zero (f : PairBound l) :
    Tendsto (firstReal l) (base unitBox) (𝓝 0) := by
  have h : unitBox ∈ sizes := fun _ => one_pos
  have t := same_box (referenceArm unitBox) (physicalArm h 2) (referenceArm unitBox)
    (referenceArm unitBox) (physicalArm h 0) (physicalArm h 1) f (spacing unitBox) rfl rfl rfl
  have u := Complex.continuous_re.continuousAt.tendsto.comp t
  exact u.congr fun w => by simp only [Function.comp_apply,original,Complex.ofReal_re]

end YMCS.Marked.LengthChange
end

end

/- ShellGluingCanonical -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)

def box (a : ℝ) (L : Period) : Shape :=
  dim (slots (L 2) a) (slots (L 0) a) (slots (L 1) a)

def probe (l : ℕ) (L : Period) (a : ℝ) :=
  (change a (beta 1 a) l (diag 0) (box a unitBox) (box a L)).re

def regularArm (h : L ∈ sizes) (j : Axis) := regular (D:=id) (spacing L) (h j)
def unitArm (L : Period) := regular (D:=id) (spacing L) one_pos

theorem probe_error (f : PairBound l) (h : L ∈ sizes) :
    Tendsto (fun w : Mesh 1 => probe l L w.a - firstReal l w) (base L) (𝓝 0) := by
  let O := referenceArm L
  let C := unitArm L
  let W := regularArm h
  let J := physicalArm h
  have a := same_box (J 2) (W 2) (J 0) (J 1) (W 0) (W 1) f (spacing L) rfl rfl rfl
  have b := same_box O C O O C C f (spacing L) rfl rfl rfl
  have v := Complex.continuous_re.continuousAt.tendsto.comp (a.sub b)
  rw [sub_zero,Complex.zero_re] at v
  refine v.congr fun w => ?_
  change (_ - _ : ℂ).re = (drift C (W 2) C C (W 0) (W 1) l w).re - _
  rw [← Complex.ofReal_re (firstReal l w),← original h,← Complex.sub_re]
  congr 1
  unfold drift O W J
  ring

end YMCS.Marked.LengthChange
end

end

/- ShellGluingMap -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)

lemma mesh_map (h : L ∈ sizes) : map Mesh.a (base L) = 𝓝[>] (0:ℝ) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.mpr
    ⟨spacing L,Eventually.of_forall fun w => w.pos⟩) ?_
  intro s hs
  have e : ∀ᶠ w in base L, w.a ∈ s := hs
  obtain ⟨δ,d,b⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp e)
  filter_upwards [Torus.sampling_at one_pos h d] with a g
  obtain ⟨w,rfl,c,m,_⟩ := g
  have t : dist (thermalNode w) (0,L) < δ := by
    rw [thermalNode,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos w.pos]
    exact max_lt c m
  exact (b (Metric.mem_ball.mpr t)) w rfl

theorem at_box (f : PairBound l) (h : L ∈ sizes) (z : ℝ) :
    Tendsto (firstReal l) (base L) (𝓝 z) ↔ Tendsto (probe l L) (𝓝[>] 0) (𝓝 z) := by
  have t := probe_error f h
  rw [← mesh_map h,tendsto_map'_iff]
  constructor
  · intro a
    have v := t.add a
    rw [zero_add] at v
    exact v.congr fun w => sub_add_cancel _ _
  intro a
  have v := a.sub t
  rw [sub_zero] at v
  exact v.congr fun w => sub_sub_cancel _ _

end YMCS.Marked.LengthChange
end

end

/- ShellGluingMoving -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}

lemma slots_limit (z : Tendsto (fun i => (D i).a) G (𝓝 0)) (h : 0 < H)
    (t : Tendsto Z₁ G (𝓝 H)) :
    Tendsto (fun i => (D i).a * (slots (Z₁ i) (D i).a:ℝ)) G (𝓝 H) := by
  have k := t.add (z.const_mul 2)
  rw [mul_zero,add_zero] at k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t k
  · refine Eventually.of_forall fun i => ?_
    have q := Nat.lt_floor_add_one ((Z₁ i / 2) / (D i).a)
    rw [div_lt_iff₀ (D i).pos] at q
    simp only [slots,side,cut,Nat.cast_add,Nat.cast_one]
    linarith
  filter_upwards [t.eventually (lt_mem_nhds h)] with i g
  have q := Nat.floor_le (div_nonneg (half_pos g).le (D i).pos.le)
  rw [le_div_iff₀ (D i).pos] at q
  simp only [slots,side,cut,Nat.cast_add,Nat.cast_one]
  linarith

def movingArm (z : Tendsto (fun i => (D i).a) G (𝓝 0)) (h : L ∈ sizes)
    (t : Tendsto Λ G (𝓝 L)) (j : Axis) : Arm D G :=
  ⟨fun i => slots (Λ i j) (D i).a,fun _ => by unfold slots side; omega,
    L j,h j,slots_limit z (h j) (tendsto_pi_nhds.mp t j)⟩

end YMCS.Marked.LengthChange
end

end

/- ShellGluingNearby -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}

theorem moving_probe (f : PairBound l) (z : Tendsto (fun i => (D i).a) G (𝓝 0))
    (h : L ∈ sizes) (t : Tendsto Λ G (𝓝 L)) :
    Tendsto (fun i => probe l (Λ i) (D i).a - probe l L (D i).a) G (𝓝 0) := by
  let A := fun j => regular z (h j)
  let B := movingArm z h t
  have v := same_box (A 2) (B 2) (A 0) (A 1) (B 0) (B 1) f z rfl rfl rfl
  have g := Complex.continuous_re.continuousAt.tendsto.comp v
  rw [Complex.zero_re] at g
  refine g.congr fun i => ?_
  simp only [probe,change,← Complex.sub_re,← sub_div,sub_sub_sub_cancel_right]
  rfl

theorem nearby (f : PairBound l) (h : L ∈ sizes) (d : 0 < δ) :
    ∃ S ∈ 𝓝 L, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ X ∈ S, dist (probe l X a) (probe l L a) < δ := by
  have v := moving_probe (D:=Prod.fst) f
    ((spacing L).comp (tendsto_fst (g:=𝓝 L))) h tendsto_snd
  obtain ⟨p,t,q,r,b⟩ := eventually_prod_iff.mp (v.eventually (Metric.ball_mem_nhds _ d))
  refine ⟨{X | q X},r,?_⟩
  rw [← mesh_map h,eventually_map]
  filter_upwards [t] with w e X a
  have k := Metric.mem_ball.mp (b e a)
  rw [Real.dist_eq,sub_zero] at k
  exact Real.dist_eq _ _ ▸ k

end YMCS.Marked.LengthChange
end

end

/- ShellGluingRational -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}

def ratSize (r : Axis → ℚ) : Period := fun j => r j

lemma find_rat (h : L ∈ sizes) {S : Set Period} (s : S ∈ 𝓝 L) :
    ∃ r : Axis → ℚ, ratSize r ∈ sizes ∧ ratSize r ∈ S := by
  obtain ⟨b,u,g⟩ := Metric.mem_nhds_iff.mp s
  choose r a c using fun j => exists_rat_btwn (lt_add_of_pos_right (L j) u)
  refine ⟨r,fun j => (h j).trans (a j),g (Metric.mem_ball.mpr ((dist_pi_lt_iff u).mpr ?_))⟩
  intro j
  rw [Real.dist_eq,ratSize,abs_of_pos (sub_pos.mpr (a j))]
  exact sub_lt_iff_lt_add'.mpr (c j)

def rationalTest (l : ℕ) (G₀ : Filter ℝ) :=
  ∀ r : Axis → ℚ, ratSize r ∈ sizes → ∃ z, Tendsto (probe l (ratSize r)) G₀ (𝓝 z)

theorem approx_const (f : PairBound l) (h : L ∈ sizes) (d : 0 < δ)
    (t : G₀ ≤ 𝓝[>] 0) (p : rationalTest l G₀) :
    ∃ z : ℝ, ∀ᶠ a in G₀, dist (probe l L a) z < δ := by
  obtain ⟨S,b,k⟩ := nearby f h (half_pos d)
  obtain ⟨r,c,v⟩ := find_rat h b
  obtain ⟨z,m⟩ := p r c
  refine ⟨z,?_⟩
  filter_upwards [k.filter_mono t,m.eventually (Metric.ball_mem_nhds _ (half_pos d))]
    with a e w
  have n := e _ v
  rw [dist_comm] at n
  exact (dist_triangle _ (probe l (ratSize r) a) _).trans_lt
    ((add_lt_add n (Metric.mem_ball.mp w)).trans_eq (add_halves _))

end YMCS.Marked.LengthChange
end

end

/- ShellGluingTest -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}

theorem rational_suffices [G₀.NeBot] (f : PairBound l) (h : L ∈ sizes)
    (t : G₀ ≤ 𝓝[>] 0) (p : rationalTest l G₀) :
    ∃ z, Tendsto (probe l L) G₀ (𝓝 z) := by
  rw [← cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε e
  obtain ⟨z,v⟩ := approx_const f h (half_pos e) t p
  refine ⟨Metric.ball z (ε/2),v,?_⟩
  intro x u y w
  exact (dist_triangle_right x y z).trans_lt
    ((add_lt_add (Metric.mem_ball.mp u) (Metric.mem_ball.mp w)).trans_eq (add_halves _))

theorem first_iff (f : PairBound l) :
    FirstEstimate l ↔ rationalTest l (𝓝[>] 0) := by
  constructor
  · intro g r h
    obtain ⟨z,t⟩ := g (ratSize r) h
    exact ⟨z,(at_box f h z).mp t⟩
  intro g L h
  obtain ⟨z,t⟩ := rational_suffices f h le_rfl g
  exact ⟨z,(at_box f h z).mpr t⟩

theorem reduced (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R) :
    FixedTorusLimit g k R ↔
      rationalTest k.natAbs (𝓝[>] 0) ∧ SeparatedProducts k.natAbs := by
  rw [reduced_abs k u v]
  exact ⟨fun h => ⟨(first_iff (pair_control h.2)).mp h.1,h.2⟩,
    fun h => ⟨(first_iff (pair_control h.2)).mpr h.1,h.2⟩⟩

end YMCS.Marked.LengthChange
end

end

/- ShellGluingBoundProbe -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}

theorem probe_bounded (f : PairBound l) (h : L ∈ sizes) :
    bounded (𝓝[>] (0:ℝ)) (probe l L) := by
  obtain ⟨C,v⟩ := first_bounded f h
  refine ⟨1+C,?_⟩
  rw [← mesh_map h,eventually_map]
  filter_upwards [v,(probe_error f h).eventually (Metric.ball_mem_nhds _ one_pos)] with w b a
  have e := Metric.mem_ball.mp a
  rw [dist_zero_right] at e
  exact (norm_le_norm_sub_add _ (firstReal l w)).trans (add_le_add e.le b)

abbrev RatBoxes := {r : Axis → ℚ // ratSize r ∈ sizes}

lemma compact_readings {J : Type} [Countable J] (F : ℕ → J → ℝ)
    (h : ∀ j, bounded atTop (fun i => F i j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∃ c, Tendsto (fun n => F (φ n) j) atTop (𝓝 c) := by
  have b (j : J) : ∃ C : ℝ, ∀ n, ‖F n j‖ ≤ C := by
    have g : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖F n j‖) := h j
    obtain ⟨C,p⟩ := g.bddAbove_range
    exact ⟨C,fun n => p (Set.mem_range_self n)⟩
  choose B w using b
  have u := isCompact_univ_pi (fun j => isCompact_Icc (a:= -B j) (b:=B j))
  obtain ⟨y,_,φ,m,t⟩ := u.tendsto_subseq (x:=F) (fun n j _ =>
    abs_le.mp (by simpa only [Real.norm_eq_abs] using w j n))
  exact ⟨φ,m,fun j => ⟨y j,tendsto_pi_nhds.mp t j⟩⟩

end YMCS.Marked.LengthChange
end

end

/- ShellGluingCompact -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}

variable {a₀ : ℕ → ℝ}

theorem extract (f : PairBound l) (u : Tendsto a₀ atTop (𝓝[>] 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      rationalTest l (map (a₀ ∘ φ) atTop) := by
  let F (n : ℕ) (r : RatBoxes) := probe l (ratSize r.val) (a₀ n)
  have w (r : RatBoxes) : bounded atTop (fun i => F i r) := by
    obtain ⟨C,b⟩ := probe_bounded f r.property
    exact ⟨C,u.eventually b⟩
  obtain ⟨φ,m,t⟩ := compact_readings F w
  refine ⟨φ,m,?_⟩
  intro r h
  obtain ⟨z,e⟩ := t ⟨r,h⟩
  exact ⟨z,tendsto_map'_iff.mpr e⟩

def solves (l : ℕ) (G₀ : Filter ℝ) (R : Period → ℝ) :=
  ∀ L ∈ sizes, Tendsto (firstReal l)
    (base L ⊓ comap Mesh.a G₀) (𝓝 (R L))

theorem solve (f : PairBound l) (t : rationalTest l G₀) [G₀.NeBot]
    (p : G₀ ≤ 𝓝[>] 0) :
    ∃ R, solves l G₀ R := by
  choose! R v using fun L h => rational_suffices f (L:=L) h p t
  refine ⟨R,fun L h => ?_⟩
  have u : Tendsto Mesh.a (base L ⊓ comap Mesh.a G₀) G₀ :=
    tendsto_comap.mono_left inf_le_right
  have b := ((v L h).comp u).sub ((probe_error f h).mono_left inf_le_left)
  rw [sub_zero] at b
  exact b.congr fun w => sub_sub_cancel _ _

end YMCS.Marked.LengthChange
end

end

/- ShellGluingProfile -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}
variable {a₀ : ℕ → ℝ} {W₀ : Period → ℝ}

lemma restricted (h : L ∈ sizes) (p : G₀ ≤ 𝓝[>] 0) :
    map Mesh.a (base L ⊓ comap Mesh.a G₀) = G₀ := by
  rw [Filter.push_pull,mesh_map h,inf_eq_right.mpr p]

lemma realizable [G₀.NeBot] (h : L ∈ sizes) (p : G₀ ≤ 𝓝[>] 0) :
    (base L ⊓ comap Mesh.a G₀).NeBot := by
  rw [neBot_inf_comap_iff_map,mesh_map h,inf_eq_right.mpr p]
  infer_instance

theorem canonical_profile (f : PairBound l) (p : G₀ ≤ 𝓝[>] 0)
    (s : solves l G₀ W₀) (h : L ∈ sizes) : Tendsto (probe l L) G₀ (𝓝 (W₀ L)) := by
  have u := ((probe_error f h).mono_left inf_le_left).add (s L h)
  rw [zero_add] at u
  rw [← restricted h p,tendsto_map'_iff]
  exact u.congr fun w => sub_add_cancel _ _

theorem continuous_profile [G₀.NeBot] (f : PairBound l) (p : G₀ ≤ 𝓝[>] 0)
    (s : solves l G₀ W₀) : ContinuousOn W₀ sizes := by
  rw [Metric.continuousOn_iff']
  intro L h ε e
  obtain ⟨S,w,b⟩ := nearby f h (half_pos e)
  filter_upwards [mem_nhdsWithin_of_mem_nhds w,self_mem_nhdsWithin] with X u v
  have t := (canonical_profile f p s v).dist (canonical_profile f p s h)
  exact (le_of_tendsto t ((b.filter_mono p).mono fun a q =>
    (q X u).le)).trans_lt (half_lt_self e)

end YMCS.Marked.LengthChange
end

end

/- ShellGluingSubsequence -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}
variable {a₀ : ℕ → ℝ} {W₀ : Period → ℝ}

def cluster (l : ℕ) (W : Period → ℝ) :=
  ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝[>] 0) ∧ solves l (map a atTop) W

theorem compactness (f : PairBound l) (u : Tendsto a₀ atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (W : Period → ℝ), StrictMono φ ∧
      solves l (map (a₀ ∘ φ) atTop) W ∧ ContinuousOn W sizes ∧ W unitBox = 0 ∧
      ∀ L ∈ sizes, (base L ⊓ comap Mesh.a (map (a₀ ∘ φ) atTop)).NeBot := by
  obtain ⟨φ,m,t⟩ := extract f u
  have p : map (a₀ ∘ φ) atTop ≤ 𝓝[>] 0 := u.comp m.tendsto_atTop
  obtain ⟨W,w⟩ := solve f t p
  refine ⟨φ,W,m,w,continuous_profile f p w,?_,fun _ h => realizable h p⟩
  have h : unitBox ∈ sizes := fun _ => one_pos
  haveI := realizable h p
  exact tendsto_nhds_unique (w _ h) ((unit_zero f).mono_left inf_le_left)

def unique (l : ℕ) :=
  ∀ R S, cluster l R → cluster l S → Set.EqOn R S sizes

lemma unique_of_first (g : FirstEstimate l) : unique l := by
  rintro R S ⟨a,u,p⟩ ⟨b,v,q⟩ L h
  obtain ⟨z,t⟩ := g L h
  haveI := realizable h (show map a atTop ≤ 𝓝[>] 0 from u)
  haveI := realizable h (show map b atTop ≤ 𝓝[>] 0 from v)
  exact (tendsto_nhds_unique (p L h) (t.mono_left inf_le_left)).trans
    (tendsto_nhds_unique (q L h) (t.mono_left inf_le_left)).symm

end YMCS.Marked.LengthChange
end

end

/- ShellGluingUniqueness -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.LengthChange
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
variable {N : Shape} {a b j r s l n : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic
variable {x : Site (rect a b r r)} {y : Site (rect a b r s)}
variable {d : ℕ} {u : ℝ} {q : Label}

open Torus.ObservationGrid Stencil Replicas
variable {ι : Type*} {G : Filter ι} {D : ι → Mesh 1} {A B R V : ι → ℕ}
variable {P : Period → ℝ} {X Y H K : ℝ}

variable {L : Period} {δ : ℝ}

open Shell.Unpaired
variable (T U M E : Arm D G)
open Shell (blocks block_length)
variable {T' M' E' : Arm D G}
variable (J₁ J₂ : Arm D G)
variable {Z₁ : ι → ℝ} {Λ : ι → Period}
variable {G₀ : Filter ℝ}
variable {a₀ : ℕ → ℝ} {W₀ : Period → ℝ}

theorem cluster_exists (f : PairBound l) : ∃ W, cluster l W := by
  obtain ⟨a,u⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨φ,W,m,v,_⟩ := compactness f u
  exact ⟨W,a ∘ φ,u.comp m.tendsto_atTop,v⟩

theorem first_of_unique (f : PairBound l) (b : unique l) : FirstEstimate l := by
  obtain ⟨W,h⟩ := cluster_exists f
  intro L u
  refine ⟨W L,(at_box f u _).mpr (tendsto_of_subseq_tendsto ?_)⟩
  intro a q
  obtain ⟨φ,V,m,v,_⟩ := compactness f q
  have p : Tendsto (a ∘ φ) atTop (𝓝[>] 0) := q.comp m.tendsto_atTop
  have r : cluster l V := ⟨a ∘ φ,p,v⟩
  rw [b W V h r u]
  exact ⟨φ,tendsto_map'_iff.mp (canonical_profile f p v u)⟩

theorem fixed_iff_unique (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R) :
    FixedTorusLimit g k R ↔
      unique k.natAbs ∧ SeparatedProducts k.natAbs := by
  rw [reduced_abs k u v]
  exact ⟨fun h => ⟨unique_of_first h.1,h.2⟩,
    fun h => ⟨first_of_unique (pair_control h.2) h.1,h.2⟩⟩

end YMCS.Marked.LengthChange
end

end

/- EnergyDiagonalBand -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

structure Band where
  d : ℕ
  value : Fin d → ℝ

def Band.moment (B : Band) (n : ℕ) := ∑ i, B.value i ^ n

def Band.read (B : Band) (p : ℝ[X]) := ∑ i, p.eval (B.value i)

lemma Band.monomial_read (B : Band) (n : ℕ) (a : ℝ) :
    B.read (monomial n a) = a * B.moment n := by
  simp only [Band.read,eval_monomial,Band.moment,Finset.mul_sum]

lemma Band.add_read (B : Band) (p q : ℝ[X]) :
    B.read (p+q) = B.read p + B.read q := by
  simp only [Band.read,eval_add,Finset.sum_add_distrib]

def SlopeLaw (U V W : Band) (c : ℝ) :=
  ∀ n : ℕ, U.moment (n+1) - V.moment (n+1) = c * (n+1) * W.moment n

theorem law_polynomial {U V W : Band} (d : U.d = V.d) (h : SlopeLaw U V W c)
    (p : ℝ[X]) : U.read p - V.read p = c * W.read (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    rw [Band.add_read,Band.add_read,map_add,Band.add_read]
    linear_combination a+b
  | monomial m a =>
    cases m with
    | zero => simp [Band.read,d]
    | succ n =>
      rw [derivative_monomial_succ,Band.monomial_read,Band.monomial_read,Band.monomial_read]
      linear_combination a * h n

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalFilter -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

def rootsExcept (S : Finset ℝ) (x : ℝ) : ℝ[X] :=
  ∏ y ∈ S.erase x, (X - C y)

def selector (S : Finset ℝ) (x : ℝ) := (X - C x) * rootsExcept S x ^ 2

lemma away {S : Finset ℝ} {x y : ℝ} (e : y ∈ S) (h : y ≠ x) :
    (rootsExcept S x).eval y = 0 := by
  rw [rootsExcept,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,e⟩) (by simp)

lemma here (S : Finset ℝ) (x : ℝ) :
    (rootsExcept S x).eval x ≠ 0 := by
  rw [rootsExcept,Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro y e
  simpa using (sub_ne_zero.mpr (Finset.ne_of_mem_erase e).symm)

lemma selector_vanish {S : Finset ℝ} {x y : ℝ} (e : y ∈ S) :
    (selector S x).eval y = 0 := by
  by_cases h : y = x
  · simp [selector,h]
  simp [selector,away e h]

lemma selected (S : Finset ℝ) (x : ℝ) : 0 < (derivative (selector S x)).eval x := by
  simp only [selector,derivative_mul,derivative_X_sub_C,eval_add,eval_mul,
    eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,one_mul]
  exact sq_pos_of_ne_zero (here _ _)

lemma killed {S : Finset ℝ} {x y : ℝ} (e : y ∈ S) (h : y ≠ x) :
    (derivative (selector S x)).eval y = 0 := by
  simp [selector,pow_two,derivative_mul,away e h]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalObstacle -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

def Band.levels (B : Band) := Finset.univ.image B.value

lemma Band.mem (B : Band) (i : Fin B.d) : B.value i ∈ B.levels :=
  mem_image_of_mem _ (mem_univ i)

lemma Band.zero {S : Finset ℝ} (B : Band) (h : B.levels ⊆ S) (x : ℝ) :
    B.read (selector S x) = 0 :=
  Finset.sum_eq_zero fun i _ => selector_vanish (h (B.mem i))

theorem obstruction {U V W : Band} (d : U.d = V.d) (b : 0 < W.d)
    (h : SlopeLaw U V W c) : c = 0 := by
  let S := U.levels ∪ V.levels ∪ W.levels
  let i : Fin W.d := ⟨0,b⟩
  let x := W.value i
  have e := law_polynomial d h (selector S x)
  rw [U.zero (by unfold S; exact subset_union_left.trans subset_union_left),
    V.zero (by unfold S; exact subset_union_right.trans subset_union_left),sub_zero] at e
  have p : 0 < W.read (derivative (selector S x)) := by
    refine Finset.sum_pos' ?_ ⟨i,mem_univ _,selected _ _⟩
    intro j _
    by_cases g : W.value j = x
    · rw [g]
      exact (selected _ _).le
    rw [killed (mem_union_right _ (W.mem j)) g]
  exact (mul_eq_zero.mp e.symm).resolve_right p.ne'

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalRays -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

def powers (u : I → ℝ) (v : I → ℕ) : ℝ := ∏ i, (u i)^(v i)

def along (v : I → ℕ) (n : ℕ) : I → ℕ := fun i => n + v i

def step (v : I → ℕ) (i : I) : I → ℕ := fun j => v j + if j = i then 1 else 0

lemma powers_add (u : I → ℝ) (v w : I → ℕ) :
    powers u (fun i => v i+w i) = powers u v * powers u w := by
  simp only [powers,pow_add,Finset.prod_mul_distrib]

lemma powers_step (u : I → ℝ) (v : I → ℕ) (n : ℕ) (i : I) :
    powers u (along (step v i) n) = powers u (along v n) * u i := by
  have e : along (step v i) n = fun j => along v n j + if j=i then 1 else 0 :=
    funext fun _ => (add_assoc _ _ _).symm
  rw [e,powers_add]
  congr 1
  simp [powers]

lemma powers_along (u : I → ℝ) (v : I → ℕ) (n : ℕ) :
    powers u (along v n) = (∏ i, u i)^n * powers u v := by
  unfold along
  rw [powers_add u (fun _ => n) v]
  simp only [powers,Finset.prod_pow]

def RayLimit (f : (I → ℕ) → ℝ) (x : ℝ) :=
  ∀ v : I → ℕ, Tendsto (fun n => f (along v n)) atTop (𝓝 x)

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalVanish -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

theorem vanish {S : Finset Ω} (h : ∀ j ∈ S, ∃ i, σ j i ≠ 1)
    (t : RayLimit (fun x => ∑ j ∈ S, a j * powers (σ j) x) c) : c = 0 := by
  induction S using Finset.induction_on generalizing a c with
  | empty =>
    have k := t 0
    simp only [Finset.sum_empty] at k
    exact tendsto_nhds_unique k tendsto_const_nhds
  | @insert j S hj ih =>
    obtain ⟨i,q⟩ := h j (mem_insert_self _ _)
    have e : c - c * σ j i = 0 := by
      apply ih (a:=fun k => a k * (σ k i - σ j i))
        (fun k g => h k (mem_insert_of_mem g))
      intro v
      refine ((t (step v i)).sub ((t v).mul_const (σ j i))).congr fun n => ?_
      simp only [sum_insert hj,powers_step,add_mul,← mul_assoc,
        add_sub_add_left_eq_sub,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    exact (mul_eq_zero.mp (show c * (1-σ j i) = 0 by rw [mul_sub,mul_one,e])).resolve_right
      (sub_ne_zero.mpr q.symm)

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalModes -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

def value (σ : Ω → I → ℝ) (a : Ω → ℝ) (x : I → ℕ) :=
  ∑' j, a j * powers (σ j) x

def diagonal (σ : Ω → I → ℝ) (a : Ω → ℝ) (r : ℝ) :=
  ∑' j, if ∀ i, σ j i = r then a j else 0

structure Modes (σ : Ω → I → ℝ) : Prop where
  pos : ∀ j i, 0 ≤ σ j i
  le : ∀ j i, σ j i ≤ 1
  thin : ∀ r : ℝ, 0 < r → {j | r ≤ ∏ i, σ j i}.Finite

lemma Modes.mass (h : Modes σ) (j : Ω) (x : I → ℕ) :
    powers (σ j) x ∈ Set.Icc 0 1 := by
  refine ⟨prod_nonneg fun i _ => pow_nonneg (h.pos j i) _,?_⟩
  exact prod_le_one (fun i _ => pow_nonneg (h.pos j i) _) fun i _ =>
    pow_le_one₀ (h.pos j i) (h.le j i)

lemma Modes.summable (h : Modes σ) (u : Summable a) (x : I → ℕ) :
    Summable (fun j => a j * powers (σ j) x) := by
  refine Summable.of_norm_bounded u.norm fun j => ?_
  rw [norm_mul,Real.norm_eq_abs (powers _ _),abs_of_nonneg (h.mass j x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.mass j x).2

lemma diag_sum (σ : Ω → I → ℝ) (u : Summable a) (r : ℝ) :
    Summable (fun j => if ∀ i, σ j i = r then a j else 0) := by
  refine Summable.of_norm_bounded u.norm fun j => ?_
  split <;> simp

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalTail -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

structure Strip (σ : Ω → I → ℝ) (a : Ω → ℝ) : Prop where
  pos : ∀ j i, 0 ≤ σ j i
  small : {j | 1 ≤ ∏ i, σ j i}.Finite
  summable : ∀ x, Summable (fun j => a j * powers (σ j) x)

def rest (σ : Ω → I → ℝ) (a : Ω → ℝ) (x : I → ℕ) (j : Ω) :=
  if (∏ i, σ j i) < 1 then a j * powers (σ j) x else 0

lemma rest_tends (h : Strip σ a) (v : I → ℕ) (j : Ω) :
    Tendsto (fun n => rest σ a (along v n) j) atTop (𝓝 0) := by
  by_cases e : (∏ i, σ j i) < 1
  · have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (prod_nonneg fun i _ => h.pos j i) e
    simpa only [rest,if_pos e,powers_along,zero_mul,mul_zero] using
      (t.mul_const (powers (σ j) v)).const_mul (a j)
  simp only [rest,if_neg e]
  exact tendsto_const_nhds

lemma rest_le (h : Strip σ a) (v : I → ℕ) (n : ℕ) (j : Ω) :
    ‖rest σ a (along v n) j‖ ≤ ‖a j * powers (σ j) v‖ := by
  unfold rest
  split
  · rename_i q
    rw [powers_along,mul_left_comm,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (prod_nonneg fun i _ => h.pos j i) _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (prod_nonneg fun i _ => h.pos j i) q.le)
  rw [norm_zero]
  exact norm_nonneg _

theorem decay (h : Strip σ a) (v : I → ℕ) :
    Tendsto (fun n => ∑' j, rest σ a (along v n) j) atTop (𝓝 0) := by
  have t := tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ))
    (h.summable v).norm (rest_tends h v) (Eventually.of_forall (rest_le h v))
  simpa only [tsum_zero] using t

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalSplit -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

def high (h : Strip σ a) :=
  h.small.toFinset.filter (fun j => ∃ i, σ j i ≠ 1)

lemma mem_high (h : Strip σ a) (j : Ω) :
    j ∈ high h ↔ 1 ≤ (∏ i, σ j i) ∧ ∃ i, σ j i ≠ 1 := by
  simp only [high,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]

lemma sum_at_zero (h : Strip σ a) : Summable a := by
  simpa [powers] using h.summable (0 : I → ℕ)

theorem decomposition (h : Strip σ a) (x : I → ℕ) :
    value σ a x - (∑' j, rest σ a x j) - diagonal σ a 1 =
    ∑ j ∈ high h, a j * powers (σ j) x := by
  have b : Summable (rest σ a x) := by
    refine Summable.of_norm_bounded (h.summable x).norm fun j => ?_
    unfold rest
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  rw [value,diagonal,← (h.summable x).tsum_sub b,
    ← ((h.summable x).sub b).tsum_sub (diag_sum σ (sum_at_zero h) 1)]
  rw [tsum_eq_sum (s:=high h)]
  · refine sum_congr rfl fun j e => ?_
    obtain ⟨q,t⟩ := (mem_high h j).mp e
    simp [rest,q.not_gt,show ¬∀ i, σ j i = 1 by simpa using t]
  intro j e
  rw [mem_high] at e
  by_cases t : ∀ i, σ j i = 1
  · simp [rest,t,powers]
  have p : (∏ i, σ j i) < 1 := lt_of_not_ge fun k => e ⟨k,by simpa using t⟩
  simp [rest,p,t]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalScale -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

theorem critical (h : Strip σ a) (b : RayLimit (value σ a) c) :
    c = diagonal σ a 1 := by
  apply sub_eq_zero.mp
  apply vanish (a:=a) (S:=high h) (σ:=σ) (fun j e => ((mem_high h j).mp e).2)
  intro v
  have t := ((b v).sub (decay h v)).sub_const (diagonal σ a 1)
  rw [sub_zero] at t
  exact t.congr fun n => decomposition h _

def rescale (σ : Ω → I → ℝ) (r : ℝ) (j : Ω) (i : I) := σ j i / r

def width (x : I → ℕ) := ∑ i, x i

lemma rescale_power (σ : Ω → I → ℝ) (j : Ω) (x : I → ℕ) (r : ℝ) :
    powers (rescale σ r j) x = powers (σ j) x / r ^ width x := by
  simp only [powers,rescale,div_pow,Finset.prod_div_distrib,width,Finset.prod_pow_eq_pow_sum]

lemma rescale_sum (σ : Ω → I → ℝ) (a : Ω → ℝ) (x : I → ℕ) (r : ℝ) :
    value (rescale σ r) a x = value σ a x / r ^ width x := by
  simp only [value,rescale_power,← mul_div_assoc,tsum_div_const]

lemma rescale_strip (h : Modes σ) (u : Summable a) (p : 0 < r) :
    Strip (rescale σ r) a := by
  refine ⟨fun j i => div_nonneg (h.pos j i) p.le,?_,?_⟩
  · refine (h.thin (r ^ Fintype.card I) (by positivity)).subset ?_
    intro j e
    simpa only [Set.mem_setOf_eq,rescale,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,one_le_div (pow_pos p _)] using e
  intro x
  simp only [rescale_power,← mul_div_assoc]
  exact (h.summable u x).div_const _

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalExtract -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

lemma rescale_diag (p : 0 < r) (σ : Ω → I → ℝ) (a : Ω → ℝ) :
    diagonal (rescale σ r) a 1 = diagonal σ a r := by
  simp only [diagonal,rescale,div_eq_one_iff_eq p.ne']

theorem read_band (h : Modes σ) (u : Summable a) (p : 0 < r)
    (b : RayLimit (fun x => value σ a x / r ^ width x) c) :
    c = diagonal σ a r := by
  rw [← rescale_diag p]
  exact critical (rescale_strip h u p) (fun v => by
    simp only [rescale_sum]
    exact b v)

lemma value_sub (h : Modes σ) (u : Summable a) (v : Summable b) (x : I → ℕ) :
    value σ (a-b) x = value σ a x - value σ b x := by
  simp only [value,Pi.sub_apply,sub_mul,(h.summable u x).tsum_sub (h.summable v x)]

lemma diagonal_sub (σ : Ω → I → ℝ) (u : Summable a) (v : Summable b) (r : ℝ) :
    diagonal σ (a-b) r = diagonal σ a r - diagonal σ b r := by
  rw [diagonal,diagonal,diagonal,← (diag_sum σ u r).tsum_sub (diag_sum σ v r)]
  exact tsum_congr fun i => by split <;> simp

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalGround -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

lemma Modes.lt (h : Modes σ) (j : Ω) (w : ¬ ∀ i, σ j i = 1) :
    (∏ i, σ j i) < 1 := by
  obtain ⟨i,e⟩ := not_forall.mp w
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  exact (mul_le_of_le_one_right (h.pos j i) (prod_le_one (fun k _ => h.pos j k)
    (fun k _ => h.le j k))).trans_lt (lt_of_le_of_ne (h.le j i) e)

theorem ground_limit (h : Modes σ) (u : Summable a) :
    RayLimit (value σ a) (diagonal σ a 1) := by
  intro v
  apply tendsto_tsum_of_dominated_convergence (f:=fun n j => a j * powers (σ j) (along v n))
    (g:=fun j => if ∀ i, σ j i = 1 then a j else 0) u.norm
  · intro j
    split
    · rename_i w
      simp [powers,w]
    rename_i w
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (prod_nonneg fun i _ => h.pos j i) (h.lt j w)
    simpa only [powers_along,zero_mul,mul_zero] using
      (t.mul_const (powers (σ j) v)).const_mul (a j)
  exact Eventually.of_forall fun n j => by
    rw [norm_mul,Real.norm_eq_abs (powers _ _),abs_of_nonneg (h.mass j _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.mass j _).2

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalThermal -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

def period (p : ℕ) (x : I → ℕ) := width x + p * Fintype.card I

lemma time_grows [Nonempty I] (p : ℕ) (v : I → ℕ) :
    Tendsto (fun n => period p (along v n)) atTop atTop := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine tendsto_atTop_mono (f:=id) (fun n => ?_) tendsto_id
  exact (Nat.le_add_right n (v i)).trans ((single_le_sum (f:=along v n)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_right _ _))

structure Leading (d : ℕ → ℝ) (r c : ℝ) : Prop where
  positive : 0 < r
  decays : Tendsto d atTop (𝓝 0)
  scaled : Tendsto (fun n => d n / r ^ n) atTop (𝓝 c)

variable {d : ℕ → ℝ}

lemma Leading.moving [Nonempty I] (h : Leading d r c) (p : ℕ) :
    RayLimit (fun x : I → ℕ => d (period p x) / r ^ width x)
      (c * r ^ (p * Fintype.card I)) := by
  intro v
  refine ((h.scaled.comp (time_grows p v)).mul_const _).congr fun n => ?_
  simp only [Function.comp_apply,period,pow_add]
  have := h.positive
  field_simp

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalReplace -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}

variable {d : ℕ → ℝ} {A : Finset I → (I → ℕ) → ℝ} {g : Finset I → ℝ}
def changes (I : Type) [Fintype I] := (univ : Finset (Finset I)).erase ∅

def response (A : Finset I → (I → ℕ) → ℝ) (d : ℕ → ℝ) (p : ℕ) (x : I → ℕ) :=
  ∑ S ∈ changes I, d (period p x) ^ (S.card - 1) * A S x

lemma response_limit [Nonempty I] (u : Tendsto d atTop (𝓝 0))
    (h : ∀ S, RayLimit (A S) (g S)) (p : ℕ) :
    RayLimit (response A d p) (∑ S ∈ changes I, (0:ℝ)^(S.card-1) * g S) := by
  intro v
  exact tendsto_finsetSum _ fun S _ =>
    (((u.comp (time_grows p v)).pow _).mul (h S v))

lemma singletons (h : ∀ i, g {i} = t) :
    (∑ S ∈ changes I, (0:ℝ)^(S.card-1) * g S) = Fintype.card I * t := by
  let P := (univ : Finset I).powersetCard 1
  have b : P ⊆ changes I := by
    intro S e
    have h := (mem_powersetCard.mp e).2
    exact mem_erase.mpr ⟨by rintro rfl; simp at h,mem_univ _⟩
  rw [← sum_subset b]
  · simp [P,powersetCard_one,h]
  intro S k e
  have w : S.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp k).1)
  have v : S.card ≠ 1 := fun u => e (mem_powersetCard.mpr ⟨subset_univ _,u⟩)
  rw [zero_pow (by omega : S.card-1 ≠ 0),zero_mul]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalLaw -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}

structure Comparison (I : Type) [Fintype I] (p : ℕ) (d : ℕ → ℝ) where
  labels : Type
  branches : labels → I → ℝ
  discrete : Modes branches
  left : labels → ℝ
  right : labels → ℝ
  sumL : Summable left
  sumR : Summable right
  reduced : Finset I → (I → ℕ) → ℝ
  ground : Finset I → ℝ
  tends : ∀ S, RayLimit (reduced S) (ground S)
  replace : ∀ x, value branches left x - value branches right x =
    d (period p x) * response reduced d p x

theorem compare [Nonempty I] (B : Comparison I p d) (h : Leading d r c)
    (u : ∀ i, B.ground {i} = t) :
    diagonal B.branches B.left r - diagonal B.branches B.right r =
      (c * r ^ (p * Fintype.card I)) * (Fintype.card I * t) := by
  rw [← diagonal_sub B.branches B.sumL B.sumR]
  have g := response_limit h.decays B.tends p
  rw [singletons u] at g
  symm
  apply read_band B.discrete (B.sumL.sub B.sumR) h.positive
  intro v
  refine (((h.moving p) v).mul (g v)).congr fun n => ?_
  change d _ / r ^ width (along v n) * _ =
    value B.branches (B.left - B.right) (along v n) / _
  rw [value_sub B.discrete B.sumL B.sumR,B.replace,div_mul_eq_mul_div]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalRigid -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}

structure Family (p : ℕ) (d : ℕ → ℝ) where
  U : ℝ → Band
  V : ℝ → Band
  ranks : ∀ r > 0, (U r).d = (V r).d
  vacuum : 0 < (V 1).d
  words : ∀ n : ℕ, Comparison (Fin (n+1)) p d
  left : ∀ n r, 0 < r → diagonal (words n).branches (words n).left r =
    r ^ (p * (n+1)) * (U r).moment (n+1)
  right : ∀ n r, 0 < r → diagonal (words n).branches (words n).right r =
    r ^ (p * (n+1)) * (V r).moment (n+1)
  gap : ∀ n i, (words n).ground {i} = (V 1).moment n

theorem rigid (F : Family p d) (h : Leading d r c) : c = 0 := by
  refine obstruction (F.ranks r h.positive) F.vacuum ?_
  intro n
  have t := compare (F.words n) h (F.gap n)
  rw [F.left n r h.positive,F.right n r h.positive,Fintype.card_fin] at t
  push_cast at t
  apply mul_left_cancel₀ (pow_ne_zero (p * (n+1)) h.positive.ne')
  rw [mul_sub,t]
  ring

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalCoefficients -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

def key (τ : Ω → Fin 1 → ℝ) (j : Ω) := τ j 0

def coeff (τ : Ω → Fin 1 → ℝ) (a : Ω → ℝ) (r : ℝ) :=
  ∑' j : key τ ⁻¹' {r}, a j.val

def single (n : ℕ) : Fin 1 → ℕ := fun _ => n

lemma coeff_mem (h : coeff τ a r ≠ 0) : ∃ j, key τ j = r := by
  by_contra e
  haveI : IsEmpty (key τ ⁻¹' {r}) := ⟨fun j => e ⟨j.val,j.property⟩⟩
  exact h (by simp [coeff])

lemma coeff_sum (τ : Ω → Fin 1 → ℝ) (u : Summable a) : Summable (coeff τ a) :=
  (u.hasSum.tsum_fiberwise (key τ)).summable

theorem grouped (h : Modes τ) (u : Summable a) (n : ℕ) :
    (∑' r, coeff τ a r * r ^ n) = value τ a (single n) := by
  have e := ((h.summable u (single n)).hasSum.tsum_fiberwise (key τ)).tsum_eq
  refine Eq.trans ?_ e
  refine tsum_congr fun r => ?_
  rw [coeff,← tsum_mul_right]
  apply tsum_congr
  intro j
  have k : τ j.val 0 = r := j.property
  simp [powers,single,k]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalFirst -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

lemma nonzero_coeff (h : Modes τ) (u : Summable a) (e : 0 < n)
    (v : value τ a (single n) ≠ 0) : ∃ r, 0 < r ∧ coeff τ a r ≠ 0 := by
  by_contra b
  apply v
  rw [← grouped h u]
  refine Eq.trans (tsum_congr (g:=fun _ => (0:ℝ)) ?_) tsum_zero
  intro r
  by_cases z : coeff τ a r = 0
  · rw [z,zero_mul]
  obtain ⟨j,w⟩ := coeff_mem z
  have g : 0 ≤ r := w ▸ h.pos j 0
  have : r = 0 := le_antisymm (le_of_not_gt fun p => b ⟨r,p,z⟩) g
  rw [this,zero_pow e.ne',mul_zero]

theorem top_coeff (h : Modes τ) (u : Summable a) (e : 0 < n)
    (v : value τ a (single n) ≠ 0) :
    ∃ r, 0 < r ∧ coeff τ a r ≠ 0 ∧ ∀ s, coeff τ a s ≠ 0 → 0 ≤ s ∧ s ≤ r := by
  obtain ⟨s,p,z⟩ := nonzero_coeff h u e v
  let S := {r : ℝ | s ≤ r ∧ coeff τ a r ≠ 0}
  have f : S.Finite := by
    refine ((h.thin _ p).image (key τ)).subset ?_
    intro r t
    obtain ⟨j,k⟩ := coeff_mem t.2
    exact ⟨j,by simpa only [Set.mem_setOf_eq,Fin.prod_univ_one] using
      (t.1.trans k.ge : s ≤ τ j 0),k⟩
  obtain ⟨r,w,b⟩ := Set.exists_max_image S id f (show S.Nonempty from ⟨s,le_rfl,z⟩)
  refine ⟨r,p.trans_le w.1,w.2,?_⟩
  intro x c
  obtain ⟨j,k⟩ := coeff_mem c
  refine ⟨k ▸ h.pos j 0,?_⟩
  by_contra! g
  exact g.not_ge (b x ⟨w.1.trans g.le,c⟩)

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalDominant -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

theorem dominant (h : Modes τ) (u : Summable a) (e : 0 < n)
    (v : value τ a (single n) ≠ 0) :
    ∃ r c : ℝ, 0 < r ∧ c ≠ 0 ∧
      Tendsto (fun m => value τ a (single m) / r^m) atTop (𝓝 c) := by
  obtain ⟨r,p,z,b⟩ := top_coeff h u e v
  refine ⟨r,coeff τ a r,p,z,?_⟩
  let f (m : ℕ) (s : ℝ) := coeff τ a s * (s/r)^m
  let g (s : ℝ) := if s = r then coeff τ a s else 0
  have t (s : ℝ) : Tendsto (fun m => f m s) atTop (𝓝 (g s)) := by
    by_cases d : coeff τ a s = 0
    · simp [f,g,d]
    by_cases k : s = r
    · simp [f,g,k,div_self p.ne']
    obtain ⟨a₁,a₂⟩ := b s d
    have u := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg a₁ p.le)
      ((div_lt_one p).mpr (lt_of_le_of_ne a₂ k))
    simpa only [f,g,if_neg k,mul_zero] using u.const_mul (coeff τ a s)
  have d (m : ℕ) (s : ℝ) : ‖f m s‖ ≤ ‖coeff τ a s‖ := by
    by_cases k : coeff τ a s = 0
    · simp [f,k]
    have q := div_nonneg (b s k).1 p.le
    unfold f
    rw [norm_mul,Real.norm_eq_abs (_^m),abs_of_nonneg (pow_nonneg q _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ q ((div_le_one p).mpr (b s k).2))
  have l := tendsto_tsum_of_dominated_convergence (f:=f) (g:=g)
    (coeff_sum τ u).norm t (Eventually.of_forall d)
  have j : ∑' s, g s = coeff τ a r := by simp [g]
  rw [j] at l
  exact l.congr fun m => by simp only [f,div_pow,← mul_div_assoc,tsum_div_const,grouped h u]

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalMean -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

abbrev meanWeight (F : Family p d) (n : ℕ) :=
  response (F.words 0).reduced d p (single n)

lemma single_time (p m : ℕ) : period p (single m) = m+p := by
  simp [period,width,single]

lemma mean_limit (F : Family p d) (q : Tendsto d atTop (𝓝 0)) :
    Tendsto (meanWeight F) atTop (𝓝 ((F.V 1).d:ℝ)) := by
  have t := response_limit q (F.words 0).tends p
  rw [singletons (F.gap 0)] at t
  have t' := t 0
  simp [Band.moment] at t'
  exact t'.congr fun n => congrArg (response (F.words 0).reduced d p) (show along (0 : Fin 1 → ℕ) n = single n by
    funext i; simp [along,single])

lemma mean_read (F : Family p d) (m : ℕ) :
    value (F.words 0).branches ((F.words 0).left - (F.words 0).right) (single m) =
      d (m+p) * meanWeight F m := by
  rw [value_sub (F.words 0).discrete (F.words 0).sumL (F.words 0).sumR,
    (F.words 0).replace,single_time]
 

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalAgreement -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

theorem mean_zero (F : Family p d) (q : Tendsto d atTop (𝓝 0)) (e : 0 < n) :
    d (n+p) * meanWeight F n = 0 := by
  rw [← mean_read]
  by_contra v
  obtain ⟨r,c,t,u,b⟩ := dominant (F.words 0).discrete
    ((F.words 0).sumL.sub (F.words 0).sumR) e v
  have a : (0:ℝ) < (F.V 1).d := by exact_mod_cast F.vacuum
  have w := mean_limit F q
  have k := b.div (w.mul_const (r^p)) (mul_pos a (pow_pos t _)).ne'
  refine (div_ne_zero u (mul_pos a (pow_pos t p)).ne') (rigid F ⟨t,q,?_⟩)
  apply (tendsto_add_atTop_iff_nat p).mp
  refine k.congr' ?_
  filter_upwards [w.eventually (lt_mem_nhds a)] with m j
  have h : 0 < meanWeight F m := j
  change value (F.words 0).branches ((F.words 0).left - (F.words 0).right) (single m) /
    r^m / (meanWeight F m * r^p) = d (m+p) / r^(m+p)
  rw [mean_read,pow_add]
  field_simp

theorem agreement (F : Family p d) (q : Tendsto d atTop (𝓝 0))
    (u : ∀ n, 0 < n → meanWeight F n ≠ 0) :
    ∀ m, p < m → d m = 0 := by
  intro m h
  have e : 0 < m-p := by omega
  simpa only [Nat.sub_add_cancel h.le] using
    (mul_eq_zero.mp (mean_zero F q e)).resolve_right (u _ e)

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalAxis -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

open Torus LengthChange Shell.Unpaired
variable {L : Period} {l : ℕ} {W R : Period → ℝ} {j : Axis}

def onAxis (L : Period) (j : Axis) (x : ℝ) : Period :=
  fun i => if i = j then x else L i

lemma on_positive (h : L ∈ sizes) (j : Axis) (b : 0 < s) : onAxis L j s ∈ sizes := by
  intro i
  unfold onAxis
  split
  · exact b
  exact h i

lemma on_self (L : Period) (j : Axis) : onAxis L j (L j) = L := by
  funext i
  by_cases t : i = j <;> simp [onAxis,t]

abbrev RayArm (L : Period) := Arm (id : Mesh 1 → Mesh 1) (base L)

lemma arm_big (T : RayArm L) (p : ℕ) : ∀ᶠ q in base L, p < T.len q := by
  have z := (spacing L).mul_const (p:ℝ)
  rw [zero_mul] at z
  filter_upwards [z.eventually_lt T.reaches T.pos] with q h
  exact_mod_cast (lt_of_mul_lt_mul_left (show q.a * (p:ℝ) < q.a * (T.len q:ℝ)
    from h) q.pos.le)

lemma on_axis (h : L ∈ sizes) (b : ContinuousOn W sizes) (T : RayArm L) (j : Axis) :
    Tendsto (fun q => W (onAxis L j (q.a * T.len q))) (base L) (𝓝 (W (onAxis L j T.size))) := by
  have z : Tendsto (fun q => onAxis L j (q.a * T.len q)) (base L)
      (𝓝[sizes] onAxis L j T.size) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_pi_nhds.mpr fun i => ?_,Eventually.of_forall fun q => on_positive h j ?_⟩
    · by_cases e : i = j
      · simp only [onAxis,if_pos e]
        exact T.reaches
      simp only [onAxis,if_neg e]
      exact tendsto_const_nhds
    exact mul_pos q.pos (by exact_mod_cast (show 0 < T.len q by have := T.big q; omega))
  exact (b _ (on_positive h j T.pos)).tendsto.comp z

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalLine -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

open Torus LengthChange Shell.Unpaired
variable {L : Period} {l : ℕ} {W R : Period → ℝ} {j : Axis}

def expansion (p : ℕ) (g : ℕ → ℝ) :=
  ∃ d : ℕ → ℝ, ∃ c : ℝ, (∀ n, p < n → d n = g n - c) ∧
    Tendsto d atTop (𝓝 0) ∧ ∃ F : Family p d, ∀ n, 0 < n → meanWeight F n ≠ 0

theorem constant {g : ℕ → ℝ} (h : expansion p g) (a : p < m) (b : p < n) :
    g m = g n := by
  obtain ⟨d,c,e,q,F,z⟩ := h
  have t := agreement F q z
  exact (sub_eq_zero.mp ((e m a).symm.trans (t m a))).trans
    (sub_eq_zero.mp ((e n b).symm.trans (t n b))).symm

def lines (p : ℕ) (W : Period → ℝ) :=
  ∀ L ∈ sizes, ∀ j : Axis, ∀ a : ℝ, 0 < a →
    expansion p (fun n => W (onAxis L j (a * n)))

theorem one_axis (h : L ∈ sizes) (v : ContinuousOn W sizes) (x : lines p W) (j : Axis) :
    W L = W (onAxis L j 1) := by
  haveI : (base L).NeBot := thermal_samples one_pos L h
  let A : RayArm L := physicalArm h j
  let B : RayArm L := referenceArm L
  have u := on_axis h v A j
  have t := on_axis h v B j
  rw [show A.size = L j from rfl,on_self] at u
  refine tendsto_nhds_unique (u.congr' ?_) t
  filter_upwards [arm_big A p,arm_big B p] with q a b
  exact constant (x L h j q.a q.pos) a b

end YMCS.Marked.ThermalRigidity
end

end

/- EnergyDiagonalTarget -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology BigOperators Classical
namespace YMCS.Marked.ThermalRigidity
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n m : ℕ} {c r s t : ℝ}

variable {Ω : Type} {σ : Ω → I → ℝ} {a b : Ω → ℝ}
variable {d : ℕ → ℝ} {p : ℕ}
variable {τ : Ω → Fin 1 → ℝ}

open Torus LengthChange Shell.Unpaired
variable {L : Period} {l : ℕ} {W R : Period → ℝ} {j : Axis}

lemma cluster_regular (f : PairBound l) (h : cluster l W) :
    ContinuousOn W sizes ∧ W unitBox = 0 := by
  obtain ⟨a,u,v⟩ := h
  have t : map a atTop ≤ 𝓝[>] 0 := u
  have p : unitBox ∈ sizes := fun _ => one_pos
  haveI := realizable p t
  exact ⟨continuous_profile f t v,
    tendsto_nhds_unique (v _ p) ((unit_zero f).mono_left inf_le_left)⟩

theorem all_axes (h : L ∈ sizes) (v : ContinuousOn W sizes) (x : lines p W) :
    W L = W unitBox := by
  have b := on_positive h 0 one_pos
  have c := on_positive b 1 one_pos
  rw [one_axis h v x 0,one_axis b v x 1,one_axis c v x 2]
  congr 1
  funext i
  fin_cases i <;> rfl

def thermalInput (l p : ℕ) :=
  ∀ W R, cluster l W → cluster l R → lines p (W-R)

theorem uniqueness (f : PairBound l) (b : thermalInput l p) : LengthChange.unique l := by
  intro W R u w L h
  obtain ⟨v,a⟩ := cluster_regular f u
  obtain ⟨z,c⟩ := cluster_regular f w
  have t := all_axes h (v.sub z) (b W R u w)
  simp only [Pi.sub_apply,a,c,sub_zero] at t
  exact sub_eq_zero.mp t

theorem construction {g B : ℝ} {k : ℤ} (a : 0 < g) (c : 0 < B)
    (q : SeparatedProducts k.natAbs) (b : thermalInput k.natAbs p) :
    FixedTorusLimit g k B :=
  (fixed_iff_unique k a c).mpr ⟨uniqueness (pair_control q) b,q⟩

end YMCS.Marked.ThermalRigidity
end

end

/- SlabSpectralPaths -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}

abbrev Mat (I : Type) := Matrix I I ℂ

def edge (v : Fin n → I) (y : I) (i : Fin n) : I := Fin.snoc (α:=fun _ => I) v y i.succ

def chain (f : Fin n → Mat I) (v : Fin n → I) (y : I) :=
  ∏ i, f i (v i) (edge v y i)

def cycle (f : Fin (n+1) → Mat I) (v : Fin (n+1) → I) :=
  chain f v (v 0)

lemma cons_chain (f : Fin (n+1) → Mat I) (v : Fin n → I) (x y : I) :
    chain f (Fin.cons x v) y =
      f 0 x (Fin.snoc (α:=fun _ => I) v y 0) * chain (fun i => f i.succ) v y := by
  simp only [chain,Fin.prod_univ_succ,edge,← Fin.cons_snoc_eq_snoc_cons,
    Fin.cons_zero,Fin.cons_succ]

lemma cons_sum [Fintype I] (f : (Fin (n+1) → I) → ℂ) :
    (∑ v, f v) = ∑ i : I, ∑ v : Fin n → I, f (Fin.cons i v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)) f,
    Fintype.sum_prod_type]
  rfl

end YMCS.Marked.Slab
end

end

/- SlabSpectralTrace -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}

variable [Fintype I] [DecidableEq I]

def word (f : Fin n → Mat I) : Mat I := (List.ofFn f).prod

lemma head (f : Fin (n+1) → Mat I) :
    word f = f 0 * word (fun i => f i.succ) := by
  rw [word,List.ofFn_succ,List.prod_cons]; rfl

lemma entries (f : Fin (n+1) → Mat I) (x y : I) :
    word f x y = ∑ v : Fin n → I, chain f (Fin.cons x v) y := by
  induction n generalizing x with
  | zero =>
    rw [head]
    simp [word,chain,edge,Fin.snoc]
  | succ n ih =>
    rw [head,Matrix.mul_apply,cons_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ih,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [cons_chain f,← Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero]

theorem trace_word (f : Fin (n+1) → Mat I) :
    trace (word f) = ∑ v, cycle f v := by
  rw [Matrix.trace,cons_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply,entries,cycle,Fin.cons_zero]

end YMCS.Marked.Slab
end

end

/- SlabSpectralMoments -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}

variable [Fintype I] [DecidableEq I] {B : Mat I}

def band (b : B.IsHermitian) : Band :=
  ⟨Fintype.card I,fun i => b.eigenvalues ((Fintype.equivFin I).symm i)⟩

lemma moments (b : B.IsHermitian) (n : ℕ) :
    trace (B^n) = ((band b).moment n : ℂ) := by
  let U : Mat I := b.eigenvectorUnitary.val
  let D : Mat I := Matrix.diagonal fun i => (b.eigenvalues i:ℂ)
  have h : B = U * D * Uᴴ := b.spectral_theorem
  have p : Uᴴ * U = 1 := b.eigenvectorUnitary.property.1
  have a : U * Uᴴ = 1 := b.eigenvectorUnitary.property.2
  have e : B^n = U * D^n * Uᴴ := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [pow_succ,pow_succ,ih]
      conv_lhs => rhs; rw [h]
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,p,Matrix.one_mul]
  rw [e,trace_mul_cycle,p,Matrix.one_mul]
  have v : (band b).moment n = ∑ i, b.eigenvalues i ^ n :=
    Equiv.sum_comp (Fintype.equivFin I).symm (fun i => b.eigenvalues i ^ n)
  rw [v]
  simp [D,diagonal_pow,trace_diagonal,Pi.pow_def]

end YMCS.Marked.Slab
end

end

/- SlabSpectralRepeated -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}

variable [Fintype I] [DecidableEq I]

theorem collapsed (B : Mat I) (e : Fin n → ℕ) :
    word (fun i => B ^ (e i)) = B ^ (∑ i, e i) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [head,Fin.sum_univ_succ,pow_add,ih (fun i => e i.succ)]

def marks (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then 0 else (1:ℕ)

lemma degree (S : Finset (Fin n)) : (∑ i, marks S i) = n-S.card := by
  have e : marks S = fun i => if i ∉ S then 1 else 0 := by
    funext i; simp [marks]
  have k : univ.filter (fun i => i ∉ S) = univ \ S := by ext; simp
  rw [e,← sum_filter,k]
  simp [card_sdiff_of_subset (subset_univ S)]

theorem repeated {B : Mat I} (b : B.IsHermitian) (S : Finset (Fin (n+1))) :
    (∑ v, (cycle (fun i => B ^ (marks S i)) v).re) = (band b).moment (n+1-S.card) := by
  rw [← Complex.re_sum,← trace_word,collapsed,degree,moments b,Complex.ofReal_re]

end YMCS.Marked.Slab
end

end

/- SlabSpectralHeat -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}

structure Heat where
  z : ℕ → ℝ
  pos : ∀ i, 0 ≤ z i
  bound : ∀ i, z i ≤ 1
  peak : z 0 = 1
  sum : Summable (fun i => z i ^ 2)

def Heat.level (A : Heat) (r : ℝ) := {i : ℕ // A.z i = r ∧ 0 < r}

lemma Heat.few (A : Heat) (p : 0 < r) : {i | r ≤ A.z i}.Finite := by
  have t := A.sum.tendsto_cofinite_zero
  have b := t.eventually (gt_mem_nhds (pow_pos p 2))
  simp only [Filter.eventually_cofinite] at b
  refine b.subset ?_
  intro i h
  exact not_lt.mpr (pow_le_pow_left₀ p.le h 2)

instance (A : Heat) (r : ℝ) : Fintype (A.level r) := by
  have f : {i | A.z i = r ∧ 0 < r}.Finite := by
    by_cases p : 0 < r
    · exact (A.few p).subset fun i h => h.1.ge
    simp [p]
  exact f.fintype

lemma Heat.top (A : Heat) : 0 < Fintype.card (A.level 1) :=
  Fintype.card_pos_iff.mpr ⟨⟨0,A.peak,one_pos⟩⟩

end YMCS.Marked.Slab
end

end

/- SlabSpectralPathsSum -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}

lemma product_sum {b : ℕ → ℝ} (h : ∀ i, 0 ≤ b i) (t : Summable b) (n : ℕ) :
    Summable (fun v : Fin n → ℕ => ∏ i, b (v i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).summable_iff]
    have k := t.mul_of_nonneg ih h (fun _ => prod_nonneg fun _ _ => h _)
    refine k.congr fun v => ?_
    change _ = ∏ i, b ((Fin.cons v.1 v.2 : Fin (n+1) → ℕ) i)
    rw [Fin.prod_univ_succ]
    simp

def branch (A : Heat) (v : Fin n → ℕ) (i : Fin n) := A.z (v i)

lemma product_le (A : Heat) (v : Fin n → ℕ) (i : Fin n) :
    (∏ j, branch A v j) ≤ A.z (v i) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (A.pos _) (prod_le_one (fun j _ => A.pos _)
    fun j _ => A.bound _)

lemma discrete (A : Heat) (n : ℕ) : Modes (branch (n:=n) A) := by
  refine ⟨fun _ _ => A.pos _,fun _ _ => A.bound _,?_⟩
  intro r p
  let S := {i | r ≤ A.z i}
  haveI : Fintype S := (A.few p).fintype
  let f (v : Fin n → S) : Fin n → ℕ := fun j => (v j).val
  refine (Set.finite_range f).subset ?_
  intro v h
  have h' : r ≤ ∏ i, branch A v i := h
  exact ⟨fun i => ⟨v i,h'.trans (product_le A v i)⟩,rfl⟩

end YMCS.Marked.Slab
end

end

/- SlabSpectralInsert -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}

structure Insertion where
  B : Mat ℕ
  adj : ∀ i j, conj (B j i) = B i j
  bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ i j, ‖B i j‖ ≤ C

def inserted (A : Heat) (B : Mat ℕ) (S : Finset (Fin n)) (i : Fin n) : Mat ℕ :=
  if i ∈ S then Matrix.diagonal (fun j => (A.z j:ℂ)) else B

def weight (A : Heat) (B : Mat ℕ) (S : Finset (Fin (n+1))) (v : Fin (n+1) → ℕ) :=
  (∏ i, A.z (v i) ^ 2) * (cycle (inserted A B S) v).re

def read (A : Heat) (B : Mat ℕ) (S : Finset (Fin (n+1))) (x : Fin (n+1) → ℕ) :=
  value (branch A) (weight A B S) x

lemma inserted_bound {B : Mat ℕ} (k : 1 ≤ c) (h : ∀ i j, ‖B i j‖ ≤ c)
    (S : Finset (Fin n)) (i : Fin n) (x y : ℕ) : ‖inserted A B S i x y‖ ≤ c := by
  unfold inserted
  split
  · by_cases e : x = y
    · subst y
      simp only [Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (A.pos _)]
      exact (A.bound _).trans k
    rw [Matrix.diagonal_apply_ne _ e,norm_zero]
    exact zero_le_one.trans k
  exact h _ _

lemma cycle_bound {B : Mat ℕ} (k : 1 ≤ c) (h : ∀ i j, ‖B i j‖ ≤ c)
    (S : Finset (Fin (n+1))) (v : Fin (n+1) → ℕ) :
    |(cycle (inserted A B S) v).re| ≤ c ^ (n+1) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [cycle,chain,norm_prod]
  exact (prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => inserted_bound k h S i _ _)).trans_eq
    (by simp)

end YMCS.Marked.Slab
end

end

/- SlabSpectralWeight -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}

lemma weights_sum (A : Heat) (B : Insertion) (S : Finset (Fin (n+1))) :
    Summable (weight A B.B S) := by
  obtain ⟨C,k,h⟩ := B.bounded
  refine Summable.of_norm_bounded ((product_sum (fun _ => sq_nonneg _) A.sum
    (n+1)).mul_right (C^(n+1))) ?_
  intro v
  have p : 0 ≤ ∏ i, A.z (v i) ^ 2 := prod_nonneg fun i _ => sq_nonneg _
  rw [weight,Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (cycle_bound k h S v) p

def includeLevel (A : Heat) (r : ℝ) (n : ℕ) : (Fin n → A.level r) ↪ (Fin n → ℕ) :=
  ⟨fun v i => (v i).val,fun _ _ e => funext fun i => Subtype.ext (congrFun e i)⟩

theorem sum_level (A : Heat) (p : 0 < r) (a : (Fin n → ℕ) → ℝ) :
    ThermalRigidity.diagonal (branch A) a r =
      ∑ v : Fin n → A.level r, a (includeLevel A r n v) := by
  unfold ThermalRigidity.diagonal
  rw [tsum_eq_sum (s := univ.map (includeLevel A r n)),Finset.sum_map]
  · refine sum_congr rfl fun v _ => if_pos ?_
    intro i
    exact (v i).property.1
  intro v h
  exact if_neg (fun w => h (mem_map.mpr ⟨fun i => ⟨v i,w i,p⟩,mem_univ _,rfl⟩))

end YMCS.Marked.Slab
end

end

/- SlabSpectralBlock -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}

def restrict (A : Heat) (B : Mat ℕ) (r : ℝ) : Mat (A.level r) :=
  Matrix.of fun i j => B i.val j.val / (r:ℂ)

lemma hermitian (A : Heat) (B : Insertion) (r : ℝ) :
    (restrict A B.B r).IsHermitian := by
  ext i j
  change conj (B.B j.val i.val / (r:ℂ)) = B.B i.val j.val / (r:ℂ)
  rw [map_div₀,Complex.conj_ofReal,B.adj]

def listAt (A : Heat) (B : Insertion) (r : ℝ) := band (hermitian A B r)

lemma at_level (p : 0 < r) (S : Finset (Fin n)) (B : Mat ℕ) (i : Fin n) (x y : A.level r) :
    inserted A B S i x.val y.val = (r:ℂ) * (restrict A B r ^ marks S i) x y := by
  by_cases h : i ∈ S
  · simp only [inserted,marks,if_pos h,pow_zero,Matrix.one_apply,Matrix.diagonal_apply]
    by_cases e : x = y
    · subst y
      simp [x.property.1]
    simp [e,show x.val ≠ y.val from fun k => e (Subtype.ext k)]
  simp only [inserted,marks,if_neg h,pow_one,restrict,Matrix.of_apply]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')).symm

lemma edge_map (f : I → J) (v : Fin n → I) (x : I) (i : Fin n) :
    edge (fun j => f (v j)) (f x) i = f (edge v x i) := by
  simp only [edge,Fin.snoc]
  split <;> rfl

end YMCS.Marked.Slab
end

end

/- SlabSpectralLevel -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}

lemma cycle_level (p : 0 < r) (S : Finset (Fin (n+1))) (B : Mat ℕ)
    (v : Fin (n+1) → A.level r) :
    cycle (inserted A B S) (includeLevel A r _ v) =
      (r:ℂ) ^ (n+1) * cycle (fun i => restrict A B r ^ marks S i) v := by
  have e (i : Fin (n+1)) :
      edge (includeLevel A r _ v) (includeLevel A r _ v 0) i =
        (edge v (v 0) i).val := edge_map (fun x : A.level r => x.val) v (v 0) i
  unfold cycle chain
  simp_rw [e]
  change (∏ i, inserted A B S i (v i).val (edge v (v 0) i).val) = _
  simp_rw [at_level p,Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin]

theorem diagonal_level (A : Heat) (p : 0 < r) (S : Finset (Fin (n+1))) (B : Insertion) :
    ThermalRigidity.diagonal (branch A) (weight A B.B S) r =
      r ^ (3 * (n+1)) * (listAt A B r).moment (n+1-S.card) := by
  rw [sum_level A p,listAt,← repeated (hermitian A B r) S,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have z (i : Fin (n+1)) : A.z (includeLevel A r _ v i) = r := (v i).property.1
  simp only [weight,z,cycle_level p,Finset.prod_const,card_univ,Fintype.card_fin,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [pow_mul,← mul_assoc,← mul_pow]
  ring

end YMCS.Marked.Slab
end

end

/- SlabSpectralShift -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}

def empty (A : Heat) : Mat ℕ := Matrix.diagonal fun i => (A.z i:ℂ)

lemma empty_bound (A : Heat) (i j : ℕ) : ‖empty A i j‖ ≤ 1 := by
  by_cases e : i = j
  · subst j
    simpa only [empty,Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (A.pos _)] using A.bound i
  simp [empty,Matrix.diagonal_apply_ne _ e]

def shift (A : Heat) (B : Insertion) (t : ℝ) : Insertion where
  B := (t:ℂ) • empty A + B.B
  adj i j := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
      Complex.conj_ofReal,B.adj]
    by_cases e : i = j
    · subst j; simp [empty]
    simp [empty,Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ (Ne.symm e)]
  bounded := by
    obtain ⟨C,k,b⟩ := B.bounded
    refine ⟨‖(t:ℂ)‖+C,le_add_of_nonneg_of_le (norm_nonneg _) k,?_⟩
    intro i j
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (b i j))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (empty_bound _ _ _)

lemma shift_twice (A : Heat) (B : Insertion) (r t : ℝ) :
    (shift A (shift A B t) r).B = (shift A B (r+t)).B := by
  simp only [shift,Complex.ofReal_add,add_smul,add_assoc]

lemma shift_zero (A : Heat) (B : Insertion) : (shift A B 0).B = B.B := by simp [shift]

end YMCS.Marked.Slab
end

end

/- SlabSpectralBinomial -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}

lemma expand [Fintype I] (f g : I → ℂ) (a : ℂ) :
    ∏ i, (a*f i + g i) = ∑ S : Finset I, a^S.card * ∏ i, (if i ∈ S then f i else g i) := by
  rw [Finset.prod_add (fun i => a*f i) g,
    show (univ : Finset I).powerset = univ by ext; simp]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.prod_ite f g,Finset.prod_mul_distrib,prod_const,mul_assoc]
  rw [show univ.filter (fun i => i ∈ S) = S by ext; simp,
    show univ.filter (fun i => i ∉ S) = univ \ S by ext; simp]

lemma expand_cycle (A : Heat) (B : Insertion) (t : ℝ) (v : Fin (n+1) → ℕ) :
    cycle (inserted A (shift A B t).B ∅) v =
    ∑ S : Finset (Fin (n+1)), (t:ℂ)^S.card * cycle (inserted A B.B S) v := by
  let j := edge v (v 0)
  have k := expand (fun i => empty A (v i) (j i)) (fun i => B.B (v i) (j i)) (t:ℂ)
  have cond (p : Prop) [Decidable p] (K L : Mat ℕ) (x y : ℕ) :
      (if p then K else L) x y = if p then K x y else L x y := by split <;> rfl
  simpa only [cycle,chain,inserted,notMem_empty,if_false,shift,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,cond,empty,j] using k

lemma expand_weight (A : Heat) (B : Insertion) (t : ℝ) (v : Fin (n+1) → ℕ) :
    weight A (shift A B t).B ∅ v =
      ∑ S : Finset (Fin (n+1)), t^S.card * weight A B.B S v := by
  simp only [weight,expand_cycle,Complex.re_sum,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end YMCS.Marked.Slab
end

end

/- SlabSpectralTranslation -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}

theorem translate (A : Heat) (B : Insertion) (t : ℝ) (x : Fin (n+1) → ℕ) :
    read A (shift A B t).B ∅ x =
      ∑ S : Finset (Fin (n+1)), t^S.card * read A B.B S x := by
  let f (S : Finset (Fin (n+1))) (v : Fin (n+1) → ℕ) :=
    t^S.card * (weight A B.B S v * powers (branch A v) x)
  have u (S : Finset (Fin (n+1))) (_ : S ∈ univ) : Summable (f S) :=
    ((discrete A _).summable (weights_sum A B S) x).mul_left _
  rw [show read A (shift A B t).B ∅ x = ∑' v, ∑ S, f S v by
    simp only [read,value,expand_weight,sum_mul,mul_assoc,f]]
  rw [Summable.tsum_finsetSum u]
  simp only [f,tsum_mul_left,read,value]

lemma changes_pos [Fintype I] {S : Finset I} (h : S ∈ changes I) : 0 < S.card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)

theorem difference (A : Heat) (B : Insertion) (d : ℕ → ℝ) (x : Fin (n+1) → ℕ) :
    read A (shift A B (d (period 3 x))).B ∅ x - read A B.B ∅ x =
      d (period 3 x) * response (read A B.B) d 3 x := by
  rw [translate,← add_sum_erase _ _ (mem_univ ∅),card_empty,pow_zero,one_mul,
    add_comm,add_sub_cancel_right,response,Finset.mul_sum]
  refine sum_congr (by ext; simp [changes]) fun S e => ?_
  have h := changes_pos e
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel h]

end YMCS.Marked.Slab
end

end

/- SlabSpectralDenominator -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}

lemma changes_one : changes (Fin 1) = {{0}} := by
  ext S
  have v : S = ∅ ∨ S = {0} := by
    by_cases p : 0 ∈ S
    · exact Or.inr (by ext x; fin_cases x; simp [p])
    exact Or.inl (by ext x; fin_cases x; simp [p])
  rcases v with rfl|rfl <;> simp [changes]

lemma one_response (A : Heat) (D : Insertion) (d : ℕ → ℝ) (x : Fin 1 → ℕ) :
    response (read A D.B) d 3 x = read A D.B {0} x := by
  simp [response,changes_one]

lemma empty_slab (A : Heat) (D : Insertion) (v : Fin 1 → ℕ) :
    weight A D.B {0} v = A.z (v 0)^2 * A.z (v 0) := by
  have q : edge v (v 0) 0 = v 0 := by simp [edge,Fin.snoc]
  simp [weight,cycle,chain,q,inserted]

theorem strictly_positive (A : Heat) (D : Insertion) (x : Fin 1 → ℕ) :
    0 < read A D.B {0} x := by
  have e := (discrete A _).summable (weights_sum A D {0}) x
  refine e.tsum_pos (fun v => ?_) (0 : Fin 1 → ℕ) ?_
  · rw [empty_slab]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (A.pos _))
      ((discrete A _).mass v x).1
  simp [empty_slab,powers,branch,A.peak]

end YMCS.Marked.Slab
end

end

/- SlabSpectralFamily -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

def Relates (A : Heat) (B D : Insertion) (d : ℕ → ℝ) :=
  ∀ (n : ℕ) (x : Fin (n+1) → ℕ),
    read A B.B ∅ x = read A (shift A D (d (period 3 x))).B ∅ x

def comparison (h : Relates A B D d) (n : ℕ) : Comparison (Fin (n+1)) 3 d where
  labels := Fin (n+1) → ℕ
  branches := branch A
  discrete := discrete A _
  left := weight A B.B ∅
  right := weight A D.B ∅
  sumL := weights_sum A B ∅
  sumR := weights_sum A D ∅
  reduced := read A D.B
  ground S := ThermalRigidity.diagonal (branch A) (weight A D.B S) 1
  tends S := ground_limit (discrete A _) (weights_sum A D S)
  replace x := (congrArg (· - read A D.B ∅ x) (h n x)).trans (difference A D d x)

def family (h : Relates A B D d) : Family 3 d where
  U := listAt A B
  V := listAt A D
  ranks _ _ := rfl
  vacuum := A.top
  words := comparison h
  left n r p := by
    simpa only [card_empty,Nat.sub_zero] using! diagonal_level A p (∅ : Finset (Fin (n+1))) B
  right n r p := by
    simpa only [card_empty,Nat.sub_zero] using! diagonal_level A p (∅ : Finset (Fin (n+1))) D
  gap n i := by
    simpa only [one_pow,one_mul,card_singleton, Nat.add_sub_cancel] using! diagonal_level A one_pos {i} D

end YMCS.Marked.Slab
end

end

/- SlabSpectralNormalize -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

lemma vacant (h : Relates A B D d) (m : ℕ) :
    meanWeight (family h) m = read A D.B {0} (ThermalRigidity.single m) :=
  one_response A D d (ThermalRigidity.single m)

def vacuumMoment (A : Heat) (B : Insertion) (S : Finset (Fin 1)) :=
  (listAt A B 1).moment (1-S.card)

lemma long_time (A : Heat) (B : Insertion) (S : Finset (Fin 1)) :
    Tendsto (fun n => read A B.B S (ThermalRigidity.single n)) atTop (𝓝 (vacuumMoment A B S)) := by
  have k := ground_limit (discrete A 1) (weights_sum A B S) (0 : Fin 1 → ℕ)
  rw [diagonal_level A one_pos S B,one_pow,one_mul] at k
  exact k.congr fun n => by
    change read A B.B S (along (0:Fin 1 → ℕ) n) = _
    rw [show along (0:Fin 1 → ℕ) n = ThermalRigidity.single n by funext i; simp [along,ThermalRigidity.single]]

theorem offset (h : Relates A B D g) : ∃ c, Tendsto g atTop (𝓝 c) := by
  have p : 0 < vacuumMoment A D {0} := by
    simp only [vacuumMoment,card_singleton,Nat.sub_self,Band.moment,pow_zero,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast A.top
  refine ⟨(vacuumMoment A B ∅ - vacuumMoment A D ∅) / vacuumMoment A D {0},(tendsto_add_atTop_iff_nat 3).mp ?_⟩
  have u := ((long_time A B ∅).sub (long_time A D ∅)).div (long_time A D {0}) p.ne'
  refine u.congr fun m => ?_
  have k := mean_read (family h) m
  rw [vacant] at k
  refine (div_eq_iff (strictly_positive A D (ThermalRigidity.single m)).ne').mpr ?_
  rw [← k]
  exact (value_sub (discrete A _) (weights_sum A B ∅) (weights_sum A D ∅) _).symm

end YMCS.Marked.Slab
end

end

/- SlabSpectralRepresentation -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

def represents (g : ℕ → ℝ) :=
  ∃ (A : Heat) (B D : Insertion), ∀ t, Relates A (shift A B t) D (fun n => t + g n)

theorem spectral_input (h : represents g) : expansion 3 g := by
  obtain ⟨A,B,D,v⟩ := h
  have k : Relates A B D g := by
    intro n x
    have u := v 0 n x
    simp only [shift_zero,zero_add] at u
    exact u
  obtain ⟨c,t⟩ := offset k
  let d := fun n => -c + g n
  have u : Relates A (shift A B (-c)) D d := v (-c)
  refine ⟨d,c,fun i _ => by unfold d; ring,?_,family u,fun n _ => ?_⟩
  · have r := t.const_add (-c)
    rw [neg_add_cancel] at r
    exact r
  rw [vacant]
  exact (strictly_positive _ _ _).ne'

open Torus LengthChange

def Representation (l : ℕ) :=
  ∀ W R, cluster l W → cluster l R → ∀ L ∈ sizes, ∀ j : Axis, ∀ a : ℝ, 0 < a →
    represents (fun n => (W-R) (onAxis L j (a * n)))

theorem spectral_construction {u R : ℝ} {k : ℤ} (b : 0 < u) (p : 0 < R)
    (s : SeparatedProducts k.natAbs) (c : Representation k.natAbs) :
    FixedTorusLimit u k R :=
  construction (p:=3) b p s (fun W V h g L v j a z =>
    spectral_input (c W V h g L v j a z))

end YMCS.Marked.Slab
end

end

/- SlabSpectralEntries -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

def boundedEntries (G : Filter ι) (Q : ι → Insertion) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ u in G, ∀ i j, ‖(Q u).B i j‖ ≤ C

def entriesLimit (G : Filter ι) (Q : ι → Insertion) (B : Insertion) :=
  ∀ i j, Tendsto (fun u => (Q u).B i j) G (𝓝 (B.B i j))

theorem select [G.NeBot] (b : boundedEntries G Q) :
    ∃ (V : Filter ι) (B : Insertion), V.NeBot ∧ V ≤ G ∧ entriesLimit V Q B := by
  obtain ⟨C,p,e⟩ := b
  let f (u : ι) (x : ℕ × ℕ) := (Q u).B x.1 x.2
  have t := isCompact_univ_pi (fun _ : ℕ × ℕ => isCompact_closedBall (0:ℂ) C)
  obtain ⟨y,r,h⟩ := t.exists_mapClusterPt (f:=G) (u:=f) (le_principal_iff.mpr
    (show ∀ᶠ u in G, f u ∈ Set.univ.pi (fun _ => Metric.closedBall 0 C) from
      e.mono fun u v x _ => by rw [Metric.mem_closedBall,dist_zero_right]; exact v _ _))
  let V := G ⊓ comap f (𝓝 y)
  haveI : V.NeBot := by
    unfold V
    rw [neBot_inf_comap_iff_map,inf_comm]
    exact h
  have k : Tendsto f V (𝓝 y) := tendsto_comap.mono_left inf_le_right
  have w (i j : ℕ) : Tendsto (fun u => (Q u).B i j) V (𝓝 (y (i,j))) :=
    tendsto_pi_nhds.mp k (i,j)
  refine ⟨V,⟨Matrix.of fun i j => y (i,j),?_,⟨C,p,?_⟩⟩,inferInstance,inf_le_left,w⟩
  · intro i j
    have g := (continuous_star.continuousAt.tendsto.comp (w j i))
    exact tendsto_nhds_unique (g.congr (fun u => (Q u).adj i j)) (w i j)
  intro i j
  exact le_of_tendsto (w i j).norm ((e.filter_mono (show V ≤ G from inf_le_left)).mono
    fun _ v => v i j)

end YMCS.Marked.Slab
end

end

/- SlabSpectralContinuity -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

structure HeatLimit (G : Filter ι) (H : ι → Heat) (A : Heat) : Prop where
  tends : ∀ i, Tendsto (fun u => (H u).z i) G (𝓝 (A.z i))
  envelope : ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧
    ∀ᶠ u in G, ∀ j, (H u).z j ^ 2 ≤ a j

theorem term_limit (h : HeatLimit G H A) (k : entriesLimit G Q B)
    (x v : Fin (n+1) → ℕ) :
    Tendsto (fun u => weight (H u) (Q u).B ∅ v * powers (branch (H u) v) x) G
      (𝓝 (weight A B.B ∅ v * powers (branch A v) x)) := by
  simp only [weight,cycle,chain,inserted,notMem_empty,if_false,powers,branch]
  exact ((tendsto_finsetProd _ fun i _ => (h.tends (v i)).pow 2).mul
    (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_finsetProd _
      fun i _ => k (v i) (edge v (v 0) i)))).mul
        (tendsto_finsetProd _ fun i _ => (h.tends (v i)).pow (x i))

theorem summand_bound {a : ℕ → ℝ} (h : ∀ j, A.z j ^ 2 ≤ a j) (u : 1 ≤ c)
    (b : ∀ i j, ‖B.B i j‖ ≤ c) (x v : Fin (n+1) → ℕ) :
    ‖weight A B.B ∅ v * powers (branch A v) x‖ ≤ (∏ i, a (v i)) * c^(n+1) := by
  rw [norm_mul,Real.norm_eq_abs (powers _ _),abs_of_nonneg ((discrete A _).mass v x).1]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((discrete A _).mass v x).2).trans ?_
  rw [weight,Real.norm_eq_abs,abs_mul,abs_of_nonneg (prod_nonneg (fun _ _ => sq_nonneg _))]
  have e := prod_le_prod (s:=univ) (fun i _ => sq_nonneg (A.z (v i))) (fun i _ => h (v i))
  exact mul_le_mul e (cycle_bound u b _ _) (abs_nonneg _)
    ((prod_nonneg fun _ _ => sq_nonneg _).trans e)

end YMCS.Marked.Slab
end

end

/- SlabSpectralPass -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

theorem read_limit (h : HeatLimit G H A) (k : entriesLimit G Q B) (b : boundedEntries G Q)
    (x : Fin (n+1) → ℕ) :
    Tendsto (fun u => read (H u) (Q u).B ∅ x) G (𝓝 (read A B.B ∅ x)) := by
  obtain ⟨a,p,s,v⟩ := h.envelope
  obtain ⟨c,u,e⟩ := b
  apply tendsto_tsum_of_dominated_convergence (f:=fun z w =>
      weight (H z) (Q z).B ∅ w * powers (branch (H z) w) x)
    (g:=fun w => weight A B.B ∅ w * powers (branch A w) x)
    ((product_sum p s (n+1)).mul_right (c^(n+1))) (term_limit h k x)
  exact (v.and e).mono fun _ j w => summand_bound j.1 u j.2 x w

lemma shifted_limit (h : HeatLimit G H A) (k : entriesLimit G Q B) (t : ℝ) :
    entriesLimit G (fun u => shift (H u) (Q u) t) (shift A B t) := by
  intro i j
  have e : Tendsto (fun u => empty (H u) i j) G (𝓝 (empty A i j)) := by
    by_cases v : i = j
    · subst j
      simp only [empty,Matrix.diagonal_apply_eq]
      exact (h.tends i).ofReal
    simp only [empty,Matrix.diagonal_apply_ne _ v]
    exact tendsto_const_nhds
  exact (e.const_mul (t:ℂ)).add (k i j)

lemma shifted_bound (H : ι → Heat) (b : boundedEntries G Q) (t : ℝ) :
    boundedEntries G (fun u => shift (H u) (Q u) t) := by
  obtain ⟨c,p,e⟩ := b
  refine ⟨‖(t:ℂ)‖+c,le_add_of_nonneg_of_le (norm_nonneg _) p,?_⟩
  filter_upwards [e] with u v i j
  refine (norm_add_le ((t:ℂ) * empty (H u) i j) ((Q u).B i j)).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (empty_bound _ _ _)) (v i j)

end YMCS.Marked.Slab
end

end

/- SlabSpectralReconstruct -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

abbrev Readings := (n : ℕ) → (Fin (n+1) → ℕ) → ℝ → ℝ
variable {C : Readings}

def records (C : Readings) (g : ℕ → ℝ) (G : Filter ι) (H : ι → Heat) (Q : ι → Insertion) :=
  ∀ n (x : Fin (n+1) → ℕ) (t : ℝ),
    Tendsto (fun u => read (H u) (shift (H u) (Q u) t).B ∅ x) G
      (𝓝 (C n x (t + g (period 3 x))))

def realized (C : Readings) (g : ℕ → ℝ) (A : Heat) :=
  ∃ B : Insertion, ∀ n (x : Fin (n+1) → ℕ) (t : ℝ),
    read A (shift A B t).B ∅ x = C n x (t + g (period 3 x))

theorem recover [G.NeBot] (h : HeatLimit G H A) (b : boundedEntries G Q)
    (w : records C g G H Q) : realized C g A := by
  obtain ⟨V,B,e,a,k⟩ := select b
  have u : HeatLimit V H A := by
    obtain ⟨f,p,s,v⟩ := h.envelope
    exact ⟨fun i => (h.tends i).mono_left a,f,p,s,v.filter_mono a⟩
  refine ⟨B,fun n x t => ?_⟩
  obtain ⟨c,q,d⟩ := shifted_bound H b t
  exact tendsto_nhds_unique (read_limit u (shifted_limit u k t)
    ⟨c,q,d.filter_mono a⟩ x) ((w n x t).mono_left a)

theorem joint (h : realized C g A) (u : realized C d A) :
    represents (fun n => g n - d n) := by
  obtain ⟨B,b⟩ := h
  obtain ⟨D,q⟩ := u
  refine ⟨A,B,D,fun t n x => ?_⟩
  rw [b,q]
  congr 1
  ring

end YMCS.Marked.Slab
end

end

/- SlabSpectralRanks -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

def normalizeHeat (h : Padded F X) (p : 0 < X 0) : Heat where
  z i := X i / X 0
  pos i := div_nonneg (h.1 i) p.le
  bound i := (div_le_one p).mpr (h.2.1 (Nat.zero_le i))
  peak := div_self p.ne'
  sum := ((h.2.2 2 (by decide)).summable.div_const (X 0 ^ 2)).congr
    (fun i => (div_pow _ _ _).symm)

lemma scaled_tail (h : Stress.Moves G U Z X F) (p : 0 < X 0)
    (w : ∀ᶠ i in G, ∀ j, (H i).z j = U i j / U i 0) :
    HeatLimit G H (normalizeHeat h.target p) := by
  refine ⟨fun j => ((h.entry j).div (h.entry 0) p.ne').congr'
    (w.mono fun i t => (t j).symm),?_⟩
  let C := F 1 + 1
  let R := X 0 / 2
  have a : 0 < R := half_pos p
  refine ⟨fun j => envelope C j / R^2,
    fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _),price_rank.div_const _,?_⟩
  filter_upwards [w,h.data,(h.sums 1 one_pos).eventually (gt_mem_nhds (lt_add_one _)),
    (h.entry 0).eventually (lt_mem_nhds (half_lt_self p))] with i e g c r j
  have b := Stress.square_envelope g c.le (le_refl 2) j
  rw [Real.norm_of_nonneg (sq_nonneg _),Nat.sub_self,pow_zero,mul_one] at b
  rw [e,div_pow]
  exact div_le_div₀ (sq_nonneg _) b (pow_pos a _) (pow_le_pow_left₀ a.le r.le _)

end YMCS.Marked.Slab
end

end

/- SlabSpectralFinite -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

structure FiniteRow where
  size : ℕ
  E : Fin size → ℝ
  pos : ∀ i, 0 ≤ E i
  order : Antitone E
  peak : 0 < pad E 0
  M : Mat (Fin size)
  herm : M.IsHermitian

def FiniteRow.sums (R : FiniteRow) (n : ℕ) := ∑ i, R.E i ^ n

lemma FiniteRow.data (R : FiniteRow) : Padded R.sums (pad R.E) := by
  refine ⟨fun j => ?_,pad_down R.pos R.order,fun _ h => pad_sum _ h⟩
  unfold pad
  split
  · exact R.pos _
  exact le_rfl

def FiniteRow.heat (R : FiniteRow) := normalizeHeat R.data R.peak

def extend (M : Mat (Fin m)) : Mat ℕ := Matrix.of fun i j =>
  if h : i < m then (if k : j < m then M ⟨i,h⟩ ⟨j,k⟩ else 0) else 0

lemma extend_adjoint {M : Mat (Fin m)} (h : M.IsHermitian) (i j : ℕ) :
    conj (extend M j i) = extend M i j := by
  simp only [extend,Matrix.of_apply]
  split_ifs <;> try simp
  exact congrArg (fun K : Mat (Fin m) => K ⟨i,by assumption⟩ ⟨j,by assumption⟩) h.eq

lemma extend_bound {M : Mat (Fin m)} (p : 0 ≤ c) (h : ∀ i j, ‖M i j‖ ≤ c) (i j : ℕ) :
    ‖extend M i j‖ ≤ c := by
  simp only [extend,Matrix.of_apply]
  split_ifs
  · exact h _ _
  all_goals simpa only [norm_zero] using p

lemma extend_value (M : Mat (Fin m)) (i j : Fin m) :
    extend M i.val j.val = M i j := by simp [extend]

end YMCS.Marked.Slab
end

end

/- SlabSpectralHilbert -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

def cost [Fintype I] (M : Mat I) := (trace (Mᴴ * M)).re

lemma one_bound [Fintype I] (M : Mat I) (i j : I) :
    ‖M i j‖^2 ≤ cost M := by
  have h : cost M = ∑ x, ∑ y, ‖M y x‖^2 := by
    simp only [cost,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
      Complex.star_def,Complex.re_sum,← Complex.normSq_eq_norm_sq]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  rw [h]
  exact (single_le_sum (f:=fun y => ‖M y j‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (single_le_sum (f:=fun x => ∑ y, ‖M y x‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))

lemma scaled_bound (h : cost R.M ≤ c) (p : 0 < t) (w : t ≤ pad R.E 0) (i j : ℕ) :
    ‖extend R.M i j / (pad R.E 0 : ℂ)‖ ≤ Real.sqrt c / t := by
  have b := extend_bound (M:=R.M) (Real.sqrt_nonneg c)
    (fun i j => Real.le_sqrt_of_sq_le ((one_bound _ i j).trans h)) i j
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.peak]
  exact div_le_div₀ (Real.sqrt_nonneg _) b p w

def FiniteRow.insert (R : FiniteRow) : Insertion where
  B := Matrix.of fun i j => extend R.M i j / (pad R.E 0:ℂ)
  adj i j := by
    simp only [Matrix.of_apply,map_div₀,Complex.conj_ofReal,extend_adjoint R.herm]
  bounded := ⟨_,le_max_left 1 _,fun i j =>
    (scaled_bound (R:=R) le_rfl R.peak le_rfl i j).trans (le_max_right _ _)⟩

end YMCS.Marked.Slab
end

end

/- SlabSpectralFiniteSum -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

def includeFin (m n : ℕ) : (Fin n → Fin m) ↪ (Fin n → ℕ) :=
  ⟨fun v i => (v i).val,fun _ _ e => funext fun i => Fin.ext (congrFun e i)⟩

lemma vanished (R : FiniteRow) (M : Mat ℕ) (v : Fin (n+1) → ℕ)
    (h : v ∉ univ.map (includeFin R.size (n+1))) :
    weight R.heat M ∅ v = 0 := by
  have e : ∃ i, ¬v i < R.size := by
    by_contra! w
    exact h (mem_map.mpr ⟨fun i => ⟨v i,w i⟩,mem_univ _,rfl⟩)
  obtain ⟨i,b⟩ := e
  have t : R.heat.z (v i) = 0 := by
    change pad R.E (v i) / pad R.E 0 = 0
    rw [pad,dif_neg b,zero_div]
  rw [weight,prod_eq_zero (mem_univ i) (by rw [t];norm_num),zero_mul]

lemma finite_sum (R : FiniteRow) (M : Mat ℕ) (x : Fin (n+1) → ℕ) :
    read R.heat M ∅ x = ∑ v : Fin (n+1) → Fin R.size,
      weight R.heat M ∅ (includeFin _ _ v) * powers (branch R.heat (includeFin _ _ v)) x := by
  rw [read,value,tsum_eq_sum (s:=univ.map (includeFin R.size (n+1))),Finset.sum_map]
  intro v h
  rw [vanished R _ _ h,zero_mul]

lemma within (R : FiniteRow) (i : Fin R.size) :
    R.heat.z i.val = R.E i / pad R.E 0 := by
  change pad R.E i.val / _ = _
  simp [pad]

end YMCS.Marked.Slab
end

end

/- SlabSpectralFactor -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

def slab [Fintype I] [DecidableEq I] (T M : Mat I) (t : ℝ) (n : ℕ) :=
  T^(n+2) * ((t:ℂ) • T + M)

def traceRead [Fintype I] [DecidableEq I] (T M : Mat I)
    (x : Fin (n+1) → ℕ) (t : ℝ) :=
  (trace (word (fun i => slab T M t (x i)))).re

def FiniteRow.T (R : FiniteRow) : Mat (Fin R.size) :=
  Matrix.diagonal fun i => (R.E i:ℂ)

lemma empty_within (R : FiniteRow) (i j : Fin R.size) :
    empty R.heat i.val j.val = R.T i j / (pad R.E 0:ℂ) := by
  rw [empty,FiniteRow.T,Matrix.diagonal_apply,Matrix.diagonal_apply,within]
  by_cases e : i = j
  · subst j; simp
  simp [e,show i.val ≠ j.val from fun k => e (Fin.ext k)]

lemma mark_within (R : FiniteRow) (i j : Fin R.size) (t : ℝ) :
    (shift R.heat R.insert t).B i.val j.val =
      ((t:ℂ) • R.T + R.M) i j / (pad R.E 0:ℂ) := by
  simp only [shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,empty_within,
    FiniteRow.insert,Matrix.of_apply,extend_value,← mul_div_assoc,← add_div]

lemma slab_entry (R : FiniteRow) (i j : Fin R.size) (t : ℝ) (n : ℕ) :
    slab R.T R.M t n i j =
      ((R.E i:ℂ)^(n+2)) * ((t:ℂ) • R.T + R.M) i j := by
  simp [slab,FiniteRow.T,diagonal_pow,Pi.pow_def,Matrix.diagonal_mul]

end YMCS.Marked.Slab
end

end

/- SlabSpectralScale -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

lemma normalized_entry (R : FiniteRow) (i j : Fin R.size) (x : ℕ) (t : ℝ) :
    ((R.heat.z i.val ^ 2 : ℝ):ℂ) * ((R.heat.z i.val ^ x : ℝ):ℂ) *
      (shift R.heat R.insert t).B i.val j.val =
      slab R.T R.M t x i j / (pad R.E 0 : ℂ)^(x+3) := by
  rw [within,mark_within,slab_entry,← Complex.ofReal_mul,mul_comm (_^2),
    ← pow_add,Complex.ofReal_pow,Complex.ofReal_div,div_pow,div_mul_div_comm,← pow_succ]

lemma scaled_cycle (R : FiniteRow) (v : Fin (n+1) → Fin R.size) (x : Fin (n+1) → ℕ)
    (t : ℝ) :
    (↑(∏ i, R.heat.z (v i).val ^ 2):ℂ) *
      (↑(powers (branch R.heat (includeFin _ _ v)) x):ℂ) *
      cycle (inserted R.heat (shift R.heat R.insert t).B ∅) (includeFin _ _ v) =
    cycle (fun i => slab R.T R.M t (x i)) v / (pad R.E 0:ℂ) ^ period 3 x := by
  have z : period 3 x = ∑ i, (x i + 3) := by
    simp [period,width,sum_add_distrib,mul_comm]
  have u (i : Fin (n+1)) : edge (includeFin R.size _ v) (includeFin _ _ v 0) i =
      (edge v (v 0) i).val := edge_map (fun j : Fin R.size => j.val) v (v 0) i
  rw [z,← Finset.prod_pow_eq_pow_sum]
  simp only [cycle,chain,u,inserted,notMem_empty,if_false,powers,branch,Complex.ofReal_prod,
    ← Finset.prod_mul_distrib,← Finset.prod_div_distrib]
  exact prod_congr rfl fun i _ => normalized_entry R (v i) (edge v (v 0) i) (x i) t

end YMCS.Marked.Slab
end

end

/- SlabSpectralIdentify -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

theorem finite_trace (R : FiniteRow) (x : Fin (n+1) → ℕ) (t : ℝ) :
    read R.heat (shift R.heat R.insert t).B ∅ x =
      traceRead R.T R.M x t / pad R.E 0 ^ period 3 x := by
  rw [finite_sum,traceRead,trace_word,Complex.re_sum,sum_div]
  refine sum_congr rfl fun v _ => ?_
  have h := congrArg Complex.re (scaled_cycle R v x t)
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,mul_right_comm] at h
  exact h

def normalized (C : Readings) (a : ℝ) : Readings :=
  fun n x t => C n x t / a ^ period 3 x

def recorded (C : Readings) (g : ℕ → ℝ) (G : Filter ι) (P : ι → FiniteRow) :=
  ∀ n (x : Fin (n+1) → ℕ) (t : ℝ), Tendsto (fun u =>
    traceRead (P u).T (P u).M x t) G (𝓝 (C n x (t + g (period 3 x))))

lemma mod_records {C : Readings} (m : Stress.Moves G
    (fun i => pad (P i).E) (fun i => (P i).sums) X F)
    (p : 0 < X 0) (b : recorded C g G P) :
    records (normalized C (X 0)) g G (fun u => (P u).heat) (fun u => (P u).insert) := by
  intro n x t
  exact ((b n x t).div ((m.entry 0).pow (period 3 x)) (pow_ne_zero _ p.ne')).congr
    fun u => (finite_trace (P u) x t).symm

end YMCS.Marked.Slab
end

end

/- SlabSpectralRecovery -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

variable {C : Readings}

structure Passes (F : ℕ → ℝ) (C : Readings) (g : ℕ → ℝ) (G : Filter ι)
    (P : ι → FiniteRow) : Prop where
  traces : ∀ n : ℕ, 0 < n → Tendsto (fun u => (P u).sums n) G (𝓝 (F n))
  bounded : ∃ c, ∀ᶠ u in G, cost (P u).M ≤ c
  marks : recorded C g G P

theorem recover_finite [G.NeBot] (f : Padded F X) (p : 0 < X 0)
    (b : Passes F C g G P) :
    realized (normalized C (X 0)) g (normalizeHeat f p) := by
  have w : Stress.Moves G (fun i => pad (P i).E) (fun i => (P i).sums) X F :=
    ⟨f,Eventually.of_forall fun i => (P i).data,b.traces⟩
  have u := scaled_tail (H:=fun i => (P i).heat) w p
    (Eventually.of_forall fun _ _ => rfl)
  refine recover u ?_ (mod_records w p b.marks)
  obtain ⟨c,v⟩ := b.bounded
  let D := Real.sqrt c / (X 0 / 2)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  filter_upwards [v,(w.entry 0).eventually (lt_mem_nhds (half_lt_self p))] with i h k j r
  exact (scaled_bound h (half_pos p) k.le j r).trans (le_max_right _ _)

end YMCS.Marked.Slab
end

end

/- SlabSpectralBasis -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

open scoped MatrixOrder ComplexOrder
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T M : Mat I} {V : Matrix I J ℂ}

def basis (V : Matrix I J ℂ) (T : Mat I) := Vᴴ * T * V

omit [DecidableEq J] in
lemma basis_mul (q : V * Vᴴ = 1) (T M : Mat I) :
    basis V (T*M) = basis V T * basis V M := by
  simp only [basis,Matrix.mul_assoc,← Matrix.mul_assoc V Vᴴ,q,Matrix.one_mul]

lemma basis_pow (p : Vᴴ * V = 1) (q : V * Vᴴ = 1) (T : Mat I) (n : ℕ) :
    basis V (T^n) = (basis V T)^n := by
  induction n with
  | zero => simp [basis,p]
  | succ n ih => rw [pow_succ,pow_succ,basis_mul q,ih]

omit [DecidableEq J] in
lemma basis_trace (q : V * Vᴴ = 1) (T : Mat I) :
    trace (basis V T) = trace T := by
  rw [basis,trace_mul_cycle,q,Matrix.one_mul]

omit [DecidableEq J] in
lemma basis_cost (q : V * Vᴴ = 1) (T : Mat I) :
    cost (basis V T) = cost T := by
  have b : (basis V T)ᴴ = basis V Tᴴ := by
    simp only [basis,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [cost,b,← basis_mul q,basis_trace q,cost]

lemma basis_word (p : Vᴴ * V = 1) (q : V * Vᴴ = 1) (f : Fin n → Mat I) :
    word (fun i => basis V (f i)) = basis V (word f) := by
  induction n with
  | zero => simp [basis,word,p]
  | succ n ih => rw [head,head f,basis_mul q,ih]

end YMCS.Marked.Slab
end

end

/- SlabSpectralSort -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

open scoped MatrixOrder ComplexOrder
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T M : Mat I} {V : Matrix I J ℂ}

lemma basis_reading (p : Vᴴ * V = 1) (q : V * Vᴴ = 1) (T M : Mat I)
    (x : Fin (n+1) → ℕ) (t : ℝ) :
    traceRead (basis V T) (basis V M) x t = traceRead T M x t := by
  have e (i : Fin (n+1)) : slab (basis V T) (basis V M) t (x i) =
      basis V (slab T M t (x i)) := by
    rw [slab,slab,basis_mul q,basis_pow p q]
    simp only [basis,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  simp only [traceRead,e,basis_word p q,basis_trace q]

open YMCS.StripPrice.Cut (Frame)

lemma sorted (F : Frame T) : ∃ e : Fin (Fintype.card I) ≃ I, Antitone (F.e ∘ e) := by
  let d := (Fintype.equivFin I).symm
  let s := Tuple.sort (fun i => -F.e (d i))
  exact ⟨s.trans d,fun i j w => neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun i => -F.e (d i)) w)⟩

lemma reorder (F : Frame T) (e : Fin m ≃ I) :
    ∃ V : Matrix I (Fin m) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ basis V T =
      Matrix.diagonal (fun i => (F.e (e i):ℂ)) := by
  let V := F.U.submatrix (Equiv.refl I) e
  refine ⟨V,?_,?_,?_⟩
  · unfold V
    rw [conjTranspose_submatrix,submatrix_mul_equiv,F.left,submatrix_one_equiv]
  · simp only [V,conjTranspose_submatrix,submatrix_mul_equiv,F.right,
      submatrix_one_equiv]
  have k : T = T.submatrix (Equiv.refl I) (Equiv.refl I) := rfl
  unfold basis V
  conv_lhs => lhs; rhs; rw [k]
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,F.read]
  exact Matrix.submatrix_diagonal_equiv _ _

end YMCS.Marked.Slab
end

end

/- SlabSpectralReduce -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

open scoped MatrixOrder ComplexOrder
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T M : Mat I} {V : Matrix I J ℂ}

open YMCS.StripPrice.Cut (Frame frame)

lemma first_pos (F : Frame T) (t : 0 < (trace T).re)
    (e : Fin m ≃ I) (a : Antitone (F.e ∘ e)) : 0 < pad (F.e ∘ e) 0 := by
  have s := pad_down (w:=F.e ∘ e) (fun _ => F.nn _) a
  have b := pad_sum (F.e ∘ e) one_pos
  simp only [pow_one,Function.comp_apply,Equiv.sum_comp] at b
  have u := F.trace 1
  simp only [pow_one] at u
  rw [u,Complex.ofReal_re] at t
  by_contra! v
  exact t.not_ge (hasSum_le (g:=fun _ : ℕ => (0:ℝ))
    (fun j => (s (Nat.zero_le j)).trans v) b hasSum_zero)

theorem row_exists (p : T.PosSemidef) (q : 0 < (trace T).re) (h : M.IsHermitian) :
    ∃ R : FiniteRow, (∀ n, R.sums n = (trace (T^n)).re) ∧
      cost R.M = cost M ∧ ∀ n (x : Fin (n+1) → ℕ) (t : ℝ),
        traceRead R.T R.M x t = traceRead T M x t := by
  let F := frame p
  obtain ⟨e,d⟩ := sorted F
  obtain ⟨V,b,c,v⟩ := reorder F e
  have m : (basis V M).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [basis,conjTranspose_mul,conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]
  let R : FiniteRow := ⟨_,F.e ∘ e,fun _ => F.nn _,d,first_pos F q e d,basis V M,m⟩
  refine ⟨R,fun n => ?_,basis_cost c M,?_⟩
  · rw [F.trace,Complex.ofReal_re]
    exact Equiv.sum_comp e (fun j => F.e j ^ n)
  intro n x t
  have a : R.T = basis V T := v.symm
  rw [a]
  exact basis_reading b c T M x t

end YMCS.Marked.Slab
end

end

/- SlabSpectralSamples -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

open scoped MatrixOrder ComplexOrder
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T M : Mat I} {V : Matrix I J ℂ}

abbrev Data := (ℕ → ℝ) × Readings

def sample (F : ℕ → ℝ) (C : Readings) : Data := (fun n => F (n+1),C)

def rowData (R : FiniteRow) := sample R.sums (fun _ x t => traceRead R.T R.M x t)

def matrixData (T M : Mat I) : Data :=
  sample (fun n => (trace (T^n)).re) (fun _ x t => traceRead T M x t)

def models (c : ℝ) : Set Data :=
  Set.range (fun R : {R : FiniteRow // cost R.M ≤ c} => rowData R.val)

def admissible (c : ℝ) := closure (models c)

lemma matrix_model (p : T.PosSemidef) (q : 0 < (trace T).re) (h : M.IsHermitian)
    (b : cost M ≤ c) : matrixData T M ∈ models c := by
  obtain ⟨R,u,v,w⟩ := row_exists p q h
  exact ⟨⟨R,v.le.trans b⟩,Prod.ext (funext fun n => u (n+1))
    (funext fun n => funext fun x => funext fun t => w n x t)⟩

theorem close_models [G.NeBot] {Y : ι → Data} {y : Data} (b : Tendsto Y G (𝓝 y))
    (t : ∀ᶠ i in G, Y i ∈ admissible c) : y ∈ admissible c :=
  isClosed_closure.mem_of_tendsto b t

theorem data_limit {Y : ι → Data} {y : Data} :
    Tendsto Y G (𝓝 y) ↔
      (∀ n, Tendsto (fun i => (Y i).1 n) G (𝓝 (y.1 n))) ∧
      (∀ n x t, Tendsto (fun i => (Y i).2 n x t) G (𝓝 (y.2 n x t))) := by
  rw [nhds_prod_eq,Filter.tendsto_prod_iff']
  simp only [tendsto_pi_nhds]

end YMCS.Marked.Slab
end

end

/- SlabSpectralClosure -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology BigOperators Classical ComplexConjugate
namespace YMCS.Marked.Slab
open ThermalRigidity
variable {I J K : Type} {n m : ℕ} {c r s t : ℝ}
variable {A : Heat}
variable {B D : Insertion}
variable {g d : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {H : ι → Heat} {Q : ι → Insertion}

open Torus Torus.ShortTrace
variable {X F : ℕ → ℝ} {U Z : ι → ℕ → ℝ}

variable {R : FiniteRow} {P : ι → FiniteRow}

open scoped MatrixOrder ComplexOrder
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {T M : Mat I} {V : Matrix I J ℂ}

def translated (C : Readings) (g : ℕ → ℝ) : Readings :=
  fun n x t => C n x (t + g (period 3 x))

theorem lift_closure {C : Readings} (f : Padded F X) (p : 0 < X 0)
    (q : sample F (translated C g) ∈ admissible c) :
    realized (normalized C (X 0)) g (normalizeHeat f p) := by
  let S := {R : FiniteRow // cost R.M ≤ c}
  let P (r : S) := r.val
  let y := sample F (translated C g)
  let G := comap (rowData ∘ P) (𝓝 y)
  haveI : G.NeBot := by
    apply Filter.comap_neBot
    intro s e
    obtain ⟨_,⟨a,rfl⟩,h⟩ := ((mem_closure_iff_frequently.mp q).and_eventually
      (show ∀ᶠ z in 𝓝 y, z ∈ s from e)).exists
    exact ⟨a,h⟩
  have w := data_limit.mp (show Tendsto (rowData ∘ P) G (𝓝 y) from tendsto_comap)
  refine recover_finite (G:=G) (P:=P) f p ⟨?_,⟨c,Eventually.of_forall fun r => r.property⟩,
    fun n x t => w.2 n x t⟩
  intro n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact w.1 m

open LengthChange

def rowInput (l : ℕ) :=
  ∀ L ∈ sizes, ∀ j : Axis, ∀ a : ℝ, 0 < a →
    ∃ (X F : ℕ → ℝ) (C : Readings), Padded F X ∧ 0 < X 0 ∧
    ∀ W, cluster l W → ∃ c, sample F
      (translated C (fun n => W (onAxis L j (a*n)))) ∈ admissible c

theorem row_representation {l : ℕ} (h : rowInput l) : Representation l := by
  intro W R w t L v j a p
  obtain ⟨X,F,C,f,q,b⟩ := h L v j a p
  obtain ⟨_,u⟩ := b W w
  obtain ⟨_,r⟩ := b R t
  exact joint (lift_closure f q u) (lift_closure f q r)

end YMCS.Marked.Slab
end

end

/- SeamTransferLinear -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

def Encodes (T : Gate W I) (μ : Measure X) (f : Patch X G m → ℂ) (A : Mat I) :=
  ∃ (S : Type) (_ : Fintype S) (w : S → Mask (Patch X G m)) (z : S → ℂ),
    f = mixture w z ∧ A = ∑ i, z i • T.value μ (w i)

lemma Encodes.one (T : Gate W I) (μ : Measure X) (f : Mask (Patch X G m)) :
    Encodes T μ (fun a => (f.f a:ℂ)) (T.value μ f) := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => 1,?_,?_⟩
  · funext a
    simp [mixture]
  simp

lemma Encodes.add {g : Patch X G m → ℂ} (a : Encodes T μ f A) (b : Encodes T μ g B) :
    Encodes T μ (fun x => f x + g x) (A+B) := by
  obtain ⟨P,p,w,z,rfl,rfl⟩ := a
  obtain ⟨Q,q,v,t,rfl,rfl⟩ := b
  refine ⟨P ⊕ Q,inferInstance,Sum.elim w v,Sum.elim z t,?_,?_⟩
  · funext x; simp [mixture,Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

lemma Encodes.scale (a : Encodes T μ f A) (c : ℂ) :
    Encodes T μ (fun x => c * f x) (c • A) := by
  obtain ⟨P,p,w,z,rfl,rfl⟩ := a
  refine ⟨P,p,w,fun i => c*z i,?_,?_⟩
  · funext x; simp only [mixture,Finset.mul_sum,mul_assoc]
  simp only [Finset.smul_sum,smul_smul]

end YMCS.Marked.Sewing
end

end

/- SeamTransferJoin -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

lemma Encodes.multiply (e : l = m+1+n) (b : Encodes T μ f A) (c : Encodes T μ g B) :
    Encodes T μ (fun x => f (left e x) * g (right e x)) (B*A) := by
  obtain ⟨D,d,w,z,rfl,rfl⟩ := b
  obtain ⟨E,q,v,t,rfl,rfl⟩ := c
  refine ⟨E × D,inferInstance,fun i => concat e (w i.2) (v i.1),fun i => t i.1 * z i.2,?_,?_⟩
  · funext x
    rw [mul_comm,mixture,mixture,mixture,Fintype.sum_prod_type,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [concat_eq,Complex.ofReal_mul]
    ring
  rw [Matrix.sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [T.join,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm (z j)]

lemma Encodes.reverse (b : Encodes T μ f A) :
    Encodes T μ (fun x => conj (f (mirror x))) Aᴴ := by
  obtain ⟨D,d,w,z,rfl,rfl⟩ := b
  refine ⟨D,d,fun i => Gate.reverse (w i),fun i => conj (z i),?_,?_⟩
  · funext x
    simp only [mixture,map_sum,map_mul,Complex.conj_ofReal]
    rfl
  simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,T.reverse_value]

lemma blank [DecidableEq I] (T : Gate W I) (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (m : ℕ) :
    Encodes T μ (fun _ : Patch X G m => 1) ((T.heat μ)^(m+1)) := by
  rw [← T.powers]
  simpa only [Mask.empty,Complex.ofReal_one] using
    (Encodes.one T μ (Mask.empty : Mask (Patch X G m)))

end YMCS.Marked.Sewing
end

end

/- SeamTransferSites -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)

def start (x : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, if i < j then x j + 3 else 0

lemma count_period (x : Fin n → ℕ) : period 3 x = ∑ j, (x j + 3) := by
  simp [period,width,sum_add_distrib,mul_comm]

lemma start_zero (x : Fin (n+1) → ℕ) :
    start x 0 = period 3 (fun i : Fin n => x i.succ) := by
  simp [start,count_period,Fin.sum_univ_succ]

lemma start_succ (x : Fin (n+1) → ℕ) (i : Fin n) :
    start x i.succ = start (fun i : Fin n => x i.succ) i := by
  simp [start,Fin.sum_univ_succ]

lemma next_period (x : Fin (n+1) → ℕ) :
    period 3 x = (x 0+3) + period 3 (fun i : Fin n => x i.succ) := by
  rw [count_period,Fin.sum_univ_succ,count_period]

lemma before (x : Fin n → ℕ) (i : Fin n) :
    start x i + 3 ≤ period 3 x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [next_period]
    cases i using Fin.cases with
    | zero => rw [start_zero]; omega
    | succ i =>
      rw [start_succ]
      exact (ih _ i).trans (Nat.le_add_left _ _)

lemma order (x : Fin n → ℕ) {i j : Fin n} (e : i < j) : start x j + 3 ≤ start x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ e).elim
    | succ j =>
      rw [start_succ]
      cases i using Fin.cases with
      | zero => rw [start_zero]; exact before _ _
      | succ i => rw [start_succ]; exact ih _ (Fin.succ_lt_succ_iff.mp e)

end YMCS.Marked.Sewing
end

end

/- SeamTransferSlab -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

lemma pad_length (m u : ℕ) : ∃ n, n+1 = (m+1)*(u+1) := by
  exact ⟨(m+1)*(u+1)-1,Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))⟩

lemma Encodes.block [DecidableEq I] (a : Encodes T μ f A)
    (t : ℝ) (k : ℕ) (e : l+1 = (m+1)*(k+3)) :
    Encodes T μ (fun y : Patch X G l => (t:ℂ) + f (crop m y 0))
      (slab (T.heat μ ^ (m+1)) A t k) := by
  obtain ⟨p,h⟩ := pad_length m (k+1)
  change p+1 = (m+1)*(k+2) at h
  have E : l = m+1+p := by rw [Nat.mul_succ] at e; omega
  have k' := ((blank T μ m).scale (t:ℂ)).add a
  have b := k'.multiply E (blank T μ p)
  simp only [match_left,mul_one,h,slab,← pow_mul] at b ⊢
  exact b

lemma room (x : Fin (n+1) → ℕ) (i : Fin (n+1)) (e : l+1 = (m+1)*period 3 x) :
    (m+1)*start x i + m ≤ l := by
  have b := Nat.mul_le_mul_left (m+1) (before x i)
  rw [Nat.mul_add,← e] at b
  omega

def decorate (f : Patch X G m → ℂ) (x : Fin n → ℕ) (t : ℝ) (y : Patch X G l) :=
  ∏ i, ((t:ℂ) + f (crop m y ((m+1)*start x i)))

end YMCS.Marked.Sewing
end

end

/- SeamTransferSplit -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

omit [TopologicalSpace X] [TopologicalSpace G] [MeasurableSpace X] [MeasurableSpace G]
    [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G] in
lemma split_decor {b c : ℕ} (e : l = b+1+c) (x : Fin (n+1+1) → ℕ)
    (u : b+1 = (m+1)*period 3 (fun i : Fin (n+1) => x i.succ))
    (v : m ≤ c) (f : Patch X G m → ℂ) (t : ℝ) :
    (fun y : Patch X G l => decorate f (fun i : Fin (n+1) => x i.succ) t (left e y) *
      ((t:ℂ) + f (crop m (right e y) 0))) = decorate f x t := by
  funext y
  rw [mul_comm,decorate,decorate,Fin.prod_univ_succ (n:=n+1),match_right,
    cut_crop _ _ _ (by omega : 0 + m ≤ c),Nat.add_zero,start_zero,u]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [start_succ,match_left,cut_crop _ _ _ (room _ i u),zero_add]

end YMCS.Marked.Sewing
end

end

/- SeamTransferStack -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

theorem Encodes.stack [DecidableEq I] (a : Encodes T μ f A)
    (t : ℝ) (x : Fin (n+1) → ℕ) (e : l+1 = (m+1)*period 3 x) :
    Encodes T μ (decorate (l:=l) f x t)
      (word (fun i => slab (T.heat μ ^ (m+1)) A t (x i))) := by
  induction n generalizing l with
  | zero =>
    rw [Slab.head,show word (fun i : Fin 0 => slab (T.heat μ ^ (m+1)) A t (x i.succ)) = 1 by
      simp [word],Matrix.mul_one]
    have k : period 3 x = x 0 + 3 := by simp [count_period]
    rw [k] at e
    have d : (decorate (l:=l) f x t) =
        (fun y : Patch X G l => (t:ℂ) + f (crop m y 0)) := by
      funext y
      simp [decorate,start]
    rw [d]
    exact a.block t _ e
  | succ n ih =>
    let y : Fin (n+1) → ℕ := fun i => x i.succ
    have h : 0 < period 3 y := by have := before y 0;omega
    obtain ⟨b,u⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos m) h).ne'
    obtain ⟨c,v⟩ := pad_length m (x 0+2)
    change c+1 = (m+1)*(x 0+3) at v
    have r : l = b+1+c := by
      rw [next_period,Nat.mul_add,← v,show (fun i : Fin (n+1) => x i.succ) = y from rfl,u] at e
      omega
    have q : m ≤ c := by rw [Nat.mul_succ] at v; omega
    rw [Slab.head,← split_decor r x u.symm q f t]
    exact (ih y u.symm).multiply r (a.block t _ v)

end YMCS.Marked.Sewing
end

end

/- SeamTransferIntegral -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

def segment (e : (N 2).val = n+1) (U : Field N) := openAt (slices e U)

lemma segment_meas (e : (N 2).val = n+1) : Measurable (segment e) :=
  (show Measurable (fun a : Ribbon N n => openAt a) by unfold openAt; fun_prop).comp
    (slices_cont e).measurable

lemma trace_mask (e : (N 2).val = n+1) (D : Gate (model p j h) I)
    (w : Mask (Interior N n)) :
    trace (D.value (sides N) w) =
      ∫ U : Field N, charge β j l U * (w.f (segment e U) : ℂ) ∂prior N := by
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) n) :=
    split_law e
  rw [D.cyclic,← q.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change w.f (segment e U) • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e,Complex.real_smul,mul_comm]

theorem trace_marked (e : (N 2).val = n+1) {w : Interior N n → ℂ}
    (b : Encodes D (sides N) w A) :
    trace A = ∫ U : Field N, charge β j l U * w (segment e U) ∂prior N := by
  obtain ⟨S,q,u,z,rfl,rfl⟩ := b
  simp only [mixture,trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum]
  simp_rw [mul_left_comm (charge β j l _) (z _)]
  rw [integral_finsetSum _ (fun i _ =>
    (integrates (LengthChange.charge_int _ _ _ _) (segment_meas e) (u i)).const_mul (z i))]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_mask e,integral_const_mul]

end YMCS.Marked.Sewing
end

end

/- SeamTransferShift -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

def atTime (N : Shape) (d : ℕ) : Site N := Pi.single 2 (d:ZMod (N 2).val)

lemma at_time (N : Shape) (d : ℕ) :
    atTime N d 2 = (d:ZMod (N 2).val) := by simp [atTime]

lemma at_add (N : Shape) (m n : ℕ) : atTime N m + atTime N n = atTime N (m+n) := by
  funext i
  by_cases h : i=2
  · subst i
    simp [atTime]
  simp [atTime,Pi.single_eq_of_ne h]

lemma move_point (e : (N 2).val = n+1) (x : Base N) (d : ℕ) (u v : Fin (n+1))
    (h : v.val = d + u.val) :
    point e (x,v) = addr (atTime N d) (point e (x,u)) := by
  have a (k : Fin (n+1)) : clock e k = (k.val:ZMod (N 2).val) := by
    rw [← clock_val e k,ZMod.natCast_zmod_val]
  change _ = point e (x,u) + atTime N d
  funext i
  fin_cases i <;> simp [point,Plane.join,atTime,a,h,add_comm]

lemma shifted_crop (e : (N 2).val = n+1) (p : d+m ≤ n) (U : Field N) :
    crop m (segment e U) d = crop m (segment e (slide (atTime N d) U)) 0 := by
  apply Prod.ext
  · funext j x
    simp only [crop,zero_add,read_eq _ _ (show d+j.val < n+1 by omega),
      read_eq _ _ (show j.val < n+1 by omega),segment,openAt]
    exact congrArg (fun z => U (z,x.2.castSucc))
      (move_point e x.1 d ⟨j.val,by omega⟩ ⟨d+j.val,by omega⟩ rfl)
  funext j x
  simp only [crop,zero_add,read_eq _ _ (show d+j.val < n by omega),
    read_eq _ _ (show j.val < n by omega),segment,openAt]
  exact congrArg (fun z => U (z,2))
    (move_point e x d ⟨j.val,by omega⟩ ⟨d+j.val,by omega⟩ rfl)

end YMCS.Marked.Sewing
end

end

/- SeamTransferReturn -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

lemma recover_patch (e : (N 2).val = r+1+r+1) (V : Interior N r) :
    early e (fill V) = V := by
  apply Prod.ext
  · funext j x
    change fill V (point e (x.1,top r j),x.2.castSucc) = V.1 j x
    simp only [fill,Fin.lastCases_castSucc]
    have v : (point e (x.1,top r j) 2).val = j.val := clock_val e _
    simp only [dif_pos (show (point e (x.1,top r j) 2).val < r+1 by omega)]
    exact congrArg (fun i => V.1 i x) (Fin.ext v)
  funext j x
  change fill V (point e (x,topBond r j),Fin.last 2) = V.2 j x
  simp only [fill,Fin.lastCases_last]
  have v : (point e (x,topBond r j) 2).val = j.val := clock_val e _
  simp only [dif_pos (show (point e (x,topBond r j) 2).val < r by omega)]
  exact congrArg (fun i => V.2 i x) (Fin.ext v)

lemma opposite_patch (e : (N 2).val = r+1+r+1) (U : Field N) :
    late e (slide (atTime N (r+1)) U) = Strip.mirror (early e U) := by
  unfold late early
  rw [match_right,match_left]
  change Strip.mirror (crop r (segment e _) (r+1)) = _
  rw [shifted_crop e (le_refl _) _]
  have a : atTime N (r+1) + atTime N (r+1) = 0 := by
    rw [at_add,show r+1+(r+1) = (N 2).val by omega,atTime,ZMod.natCast_self,Pi.single_zero]
  have k : slide (atTime N (r+1)) (slide (atTime N (r+1)) U) = U := by
    funext z
    change U (z.1 + atTime N (r+1) + atTime N (r+1),z.2) = U z
    rw [add_assoc,a,add_zero]
  rw [k]
  rfl

end YMCS.Marked.Sewing
end

end

/- SeamTransferCentral -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

lemma center_margin (e : (N 2).val = r+1+r+1) (h : 3 ≤ d) (w : r = d+d) :
    margin r 2 (atTime N d) := by
  unfold margin
  rw [at_time,ZMod.val_natCast_of_lt (by omega : d < (N 2).val)]
  omega

lemma center_back (e : (N 2).val = r+1+r+1) (w : r = d+d) :
    addr (atTime N (r+1)) (reflectSite (atTime N d)) = atTime N d := by
  change reflectSite (atTime N d) + atTime N (r+1) = atTime N d
  funext i
  rw [Pi.add_apply]
  by_cases h : i = 2
  · subst i
    have v : (d:ZMod (N 2).val) + 1 + (d:ZMod (N 2).val) + (r+1:ℕ) = 0 := by
      push_cast
      have z : ((d+1+d+(r+1):ℕ):ZMod (N 2).val) = 0 := by
        rw [show d+1+d+(r+1) = (N 2).val by omega,ZMod.natCast_self]
      push_cast at z
      exact z
    change -(atTime N d 2) - 1 + atTime N (r+1) 2 = _
    rw [at_time,at_time]
    have a : ((r+1:ℕ):ZMod (N 2).val) + (r+1:ℕ) = 0 := by
      rw [← Nat.cast_add,show r+1+(r+1) = (N 2).val by omega,ZMod.natCast_self]
    linear_combination a - v
  rw [reflected_space _ h]
  simp [atTime,Pi.single_eq_of_ne h]

end YMCS.Marked.Sewing
end

end

/- SeamTransferDetector -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

def detector (a b r d : ℕ) (u β : ℝ) (l : ℕ) (M : ℕ+) (i : Axis) (V : Port a b r) : ℂ :=
  Q u β l M (Cyclic.diag i) (atTime (rect a b r r) d) (fill V)

lemma detector_cont : Continuous (detector a b r d u β l M i) :=
  (((Y_continuous β (atTime (rect a b r r) d) (Cyclic.diag i)).sub
    (continuous_const (y:=center β l M (Cyclic.diag i)))).div_const ((u:ℂ)^3)).comp fill_cont

lemma detector_symm (v : 3 ≤ d) (w : r = d+d) (V : Port a b r) :
    conj (detector a b r d u β l M i (Strip.mirror V)) = detector a b r d u β l M i V := by
  let e := count a b r r
  have eq : Strip.mirror V = late e (slide (atTime _ (r+1)) (fill V)) := by
    rw [opposite_patch,recover_patch]
    rfl
  rw [eq,detector,conj_Q,← patch_reflection,local_Q e _ _ _ _ _ _ (center_margin e v w),
    reflected_Q]
  rw [show Half.parity 2 (Cyclic.diag i) = 1 by simp [Half.parity,Cyclic.diag],one_mul]
  rw [Q,Y_slide,center_back e w]
  rfl

end YMCS.Marked.Sewing
end

end

/- SeamTransferSymmetry -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

theorem encode_symmetric (T : Gate W I) (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (c : Continuous f)
    (q : ∀ x, conj (f (Strip.mirror x)) = f x) :
    ∃ A, Encodes T μ f A ∧ A.IsHermitian := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have w : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  obtain ⟨g,z,e⟩ := separate u c.measurable w
  have h : ∃ A, Encodes T μ f A := ⟨_,_,inferInstance,g,z,e,rfl⟩
  obtain ⟨A,h⟩ := h
  refine ⟨(1/2:ℂ) • (A+Aᴴ),?_,?_⟩
  · have p := (h.add h.reverse).scale (1/2)
    rw [show (fun x => (1/2:ℂ)*(f x + conj (f (Strip.mirror x)))) = f from
      funext fun x => by rw [q];ring] at p
    exact p
  rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose]
  simp [add_comm]

end YMCS.Marked.Sewing
end

end

/- SeamTransferPlace -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

lemma locate (w : r = d+d) :
    LengthChange.Match (atTime (rect a b r r) d) (atTime (rect a b r s) d) := by
  refine ⟨by simp [atTime];rfl,by simp [atTime];rfl,?_⟩
  rw [at_time,at_time,ZMod.val_natCast_of_lt (by rw [LengthChange.count];omega),
    ZMod.val_natCast_of_lt (by rw [LengthChange.count];omega)]

lemma at_front (v : 3 ≤ d) (w : r = d+d) (U : Field (rect a b r s)) :
    detector a b r d u β l M i (crop r (segment (N:=rect a b r s) (count a b r s) U) 0) =
      Q u β l M (Cyclic.diag i) (atTime _ d) U := by
  have h := LengthChange.same_clover (β:=β) (locate w)
    (center_margin (count a b r r) v w) U (Cyclic.diag i)
  unfold LengthChange.shortField LengthChange.front at h
  rw [match_left] at h
  rw [detector,Q,Q]
  exact congrArg (fun z => (z - center β l M (Cyclic.diag i)) / (u:ℂ)^3) h


lemma advance_center (U : Field N) :
    Q u β l M (Cyclic.diag i) (atTime N d) (slide (atTime N s) U) =
    Q u β l M (Cyclic.diag i) (atTime N (d+s)) U := by
  rw [Q,Q,Y_slide,show addr (atTime N s) (atTime N d) = atTime N (d+s) from at_add N d s]

lemma at_zero (v : 3 ≤ d) (w : r = d+d) (bnd : r+1 ≤ n)
    (U : Field (dim (n+1) a b)) :
    detector a b r d u β l M i (crop r (segment (N:=dim (n+1) a b) (height a b (by omega : 0 < n+1)) U) 0) =
      Q u β l M (Cyclic.diag i) (atTime _ d) U := by
  obtain ⟨m,rfl⟩ : ∃ m, n = r+1+m := ⟨n-(r+1),by omega⟩
  exact at_front (s:=m) (a:=a) (b:=b) v w U

lemma at_offset (v : 3 ≤ d) (w : r = d+d) (bnd : r+1 ≤ n) (z : s+r ≤ n)
    (U : Field (dim (n+1) a b)) :
    detector a b r d u β l M i (crop r (segment (N:=dim (n+1) a b) (height a b (by omega : 0 < n+1)) U) s) =
      Q u β l M (Cyclic.diag i) (atTime _ (d+s)) U := by

  have g := shifted_crop (height a b (by omega : 0 < n+1)) z U
  have h := at_zero (u:=u) (β:=β) (l:=l) (M:=M) (i:=i) (a:=a) (b:=b)
    v w bnd (slide (atTime _ s) U)
  exact (congrArg (detector a b r d u β l M i) g).trans (h.trans (advance_center U))

end YMCS.Marked.Sewing
end

end

/- SeamTransferTests -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

def observed (u β : ℝ) (l : ℕ) (M : ℕ+) (i : Axis) (d : ℕ) (U : Field N) :=
  Q u β l M (Cyclic.diag i) (atTime N d) U

def reading (u β : ℝ) (l : ℕ) (M : ℕ+) (i : Axis) (r d : ℕ)
    (x : Fin n → ℕ) (t : ℝ) (U : Field N) :=
  ∏ j, ((t:ℂ) + observed u β l M i (d+(r+1)*start x j) U)

def pair (u β : ℝ) (l : ℕ) (M : ℕ+) (i : Axis) (r d : ℕ) (U : Field N) :=
  observed u β l M i d U * observed u β l M i (d+(r+1)) U

lemma observed_cont : Continuous (observed (N:=N) u β l M i d) :=
  ((Y_continuous _ _ _).sub continuous_const).div_const _

lemma reading_cont {x : Fin n → ℕ} :
    Continuous (reading (N:=N) u β l M i r d x t) :=
  continuous_finsetProd _ fun _ _ => continuous_const.add observed_cont

lemma pair_cont : Continuous (pair (N:=N) u β l M i r d) :=
  observed_cont.mul observed_cont

end YMCS.Marked.Sewing
end

end

/- SeamTransferUniform -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}


lemma det_trace (e : (N 2).val = n+1) (p : 0 ≤ β) (j l : ℕ)
    (H : AllMat (Row N) → Mat J) (h : Amplifies (fun z => z^l) H)
    (D : Gate (model (N:=N) p j h) I) (w : Interior N n → ℂ)
    (A : Mat I) (c : Encodes D (sides N) w A) :
    trace A = ∫ U : Field N, charge β j l U * w (segment e U) ∂prior N :=
  trace_marked e c

set_option maxHeartbeats 300000 in
lemma uniform_trace {w : Port a b n → ℂ} (b₀ : Encodes D₀ (sides (dim 1 a b)) w A) :
    trace A = ∫ U : Field (dim (n+1) a b), charge β j l U *
      w (segment (N:=dim (n+1) a b) (height a b (by omega : 0 < n+1)) U) ∂prior (dim (n+1) a b) := by
  have u := det_trace (I:=I) (J:=J) (N:=dim (n+1) a b)
    (height a b (Nat.succ_pos n)) p j l
  exact u H e₀ D₀ w A b₀

lemma uniform_blank [DecidableEq I] (D₀ : Gate (model (N:=dim 1 a b) p j e₀) I)
    (k r : ℕ) (q : 0 < k) :
    trace ((D₀.heat (sides (dim 1 a b))^(r+1))^k) =
      ∫ U : Field (dim ((r+1)*k) a b), charge β j l U ∂prior (dim ((r+1)*k) a b) := by
  rw [← pow_mul]
  obtain ⟨m,z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos r) q).ne'
  rw [z]
  simpa only [mul_one] using uniform_trace (a:=a) (b:=b) (D₀:=D₀) (blank D₀ (sides (dim 1 a b)) m)

end YMCS.Marked.Sewing
end

end

/- SeamTransferPair -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

lemma pair_test (v : 3 ≤ d) (w : r = d+d) (U : Field (rect a b r r)) :
    detector a b r d u β l M i (left (m:=r) (n:=r) rfl
      (segment (N:=rect a b r r) (count a b r r) U)) *
    detector a b r d u β l M i (right (m:=r) (n:=r) rfl
      (segment (N:=rect a b r r) (count a b r r) U)) =
    pair u β l M i r d U := by
  rw [match_left,match_right]
  exact congrArg₂ (· * ·) (at_front (a:=a) (b:=b) (s:=r) v w U)
    (at_offset (a:=a) (b:=b) (s:=r+1) v w (by omega) (le_refl (r+1+r)) U)

theorem pair_trace (v : 3 ≤ d) (w : r = d+d)
    (c : Encodes D₀ (sides (dim 1 a b)) (detector a b r d u β l M i) A)
    (q : A.IsHermitian) :
    cost A = (∫ U : Field (rect a b r r),
      charge β j l U * pair u β l M i r d U ∂prior _).re := by
  rw [cost,q.eq,uniform_trace (c.multiply rfl c)]
  refine congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun U => ?_))
  exact congrArg (charge β j l U * ·) (pair_test (a:=a) (b:=b) v w U)

end YMCS.Marked.Sewing
end

end

/- SeamTransferRead -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

lemma period_big (x : Fin (n+1) → ℕ) : 3 ≤ period 3 x := by
  have b := before x 0
  omega

lemma read_test (v : 3 ≤ d) (w : r = d+d) (x : Fin (n+1) → ℕ)
    (e : m+1 = (r+1)*period 3 x) (U : Field (dim (m+1) a b)) :
    decorate (detector a b r d u β l M i) x t
      (segment (N:=dim (m+1) a b) (height a b (Nat.succ_pos m)) U) =
    reading u β l M i r d x t U := by
  have h := Nat.mul_le_mul_left (r+1) (period_big x)
  rw [← e] at h
  unfold decorate reading
  refine prod_congr rfl fun j _ => congrArg ((t:ℂ) + ·) ?_
  exact at_offset (a:=a) (b:=b) v w (by omega) (room x j e) U

theorem read_trace [DecidableEq I] (v : 3 ≤ d) (w : r = d+d)
    (c : Encodes D₀ (sides (dim 1 a b)) (detector a b r d u β l M i) A)
    (x : Fin (n+1) → ℕ) (t : ℝ) :
    traceRead (D₀.heat (sides (dim 1 a b))^(r+1)) A x t =
      (∫ U : Field (dim ((r+1)*period 3 x) a b),
        charge β j l U * reading u β l M i r d x t U ∂prior _).re := by
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (Nat.succ_pos r) (by have := period_big x;omega : 0 < period 3 x)).ne'
  rw [traceRead,e,uniform_trace (c.stack t x e.symm)]
  refine congrArg Complex.re (integral_congr_ae (Eventually.of_forall fun U => ?_))
  exact congrArg (charge β j l U * ·) (read_test (a:=a) (b:=b) v w x e.symm U)

end YMCS.Marked.Sewing
end

end

/- SeamTransferScale -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable [DecidableEq I]

lemma slab_scale (A B : Mat I) (ρ : ℝ) (t : ℝ) (n : ℕ) :
    slab ((ρ:ℂ) • A) ((ρ:ℂ) • B) t n =
    ((ρ:ℂ)^(n+3)) • slab A B t n := by
  rw [slab,slab,smul_pow,smul_comm (t:ℂ) (ρ:ℂ),← smul_add,
    smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ (ρ:ℂ) (n+2)]

lemma word_scale (A B : Mat I) (ρ : ℝ) (t : ℝ) (x : Fin n → ℕ) :
    word (fun i => slab ((ρ:ℂ) • A) ((ρ:ℂ) • B) t (x i)) =
      ((ρ:ℂ)^period 3 x) • word (fun i => slab A B t (x i)) := by
  induction n with
  | zero => simp [count_period,Slab.word]
  | succ n ih =>
    rw [Slab.head,Slab.head (fun i => slab A B t (x i)),slab_scale,ih (fun i => x i.succ),
      smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,next_period]

lemma read_scale (A B : Mat I) (ρ : ℝ) (t : ℝ) (x : Fin (n+1) → ℕ) :
    traceRead ((ρ:ℂ) • A) ((ρ:ℂ) • B) x t = ρ^period 3 x * traceRead A B x t := by
  rw [traceRead,traceRead,word_scale,trace_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]

end YMCS.Marked.Sewing
end

end

/- SeamTransferScaled -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable [DecidableEq I] {ρ : ℝ}

lemma cost_scale (A : Mat I) (ρ : ℝ) :
    cost ((ρ:ℂ) • A) = ρ^2 * cost A := by
  rw [cost,cost,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,smul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,sq]

lemma power_scale (A : Mat I) (ρ : ℝ) (n : ℕ) :
    (trace (((ρ:ℂ) • A)^n)).re = ρ^n*(trace (A^n)).re := by
  rw [smul_pow,trace_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]

lemma scaled_model (p : A.PosSemidef) (q : 0 < (trace A).re) (h : B.IsHermitian)
    (u : 0 < ρ) {c : ℝ} (w : ρ^2 * cost B ≤ c) :
    Slab.matrixData ((ρ:ℂ) • A) ((ρ:ℂ) • B) ∈ Slab.models c := by
  apply Slab.matrix_model (p.smul (Complex.zero_le_real.mpr u.le))
  · rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact mul_pos u q
  · rw [Matrix.IsHermitian,conjTranspose_smul,h.eq,Complex.star_def,Complex.conj_ofReal]
  rw [cost_scale]
  exact w

end YMCS.Marked.Sewing
end

end

/- SeamTransferData -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable {ρ c : ℝ}

structure Station where
  a : ℕ
  b : ℕ
  r : ℕ
  d : ℕ
  u : ℝ
  β : ℝ
  l : ℕ
  M : ℕ+
  i : Axis
  ρ : ℝ

namespace Station
variable (P : Station)

def valid := 3 ≤ P.d ∧ P.r = P.d+P.d ∧ 0 ≤ P.β ∧ 0 < P.ρ

abbrev box (k : ℕ) := dim ((P.r+1)*k) P.a P.b

def polyZ (j k : ℕ) :=
  (∫ U : Field (P.box k), charge P.β j P.l U ∂prior (P.box k)).re

def polyCost (j : ℕ) :=
  P.ρ^2*(∫ U : Field (rect P.a P.b P.r P.r), charge P.β j P.l U *
    pair P.u P.β P.l P.M P.i P.r P.d U ∂prior (rect P.a P.b P.r P.r)).re

def polyData (j : ℕ) : Slab.Data :=
  Slab.sample (fun k => P.ρ^k * P.polyZ j k)
    (fun _ x t => P.ρ^period 3 x *
      (∫ U : Field (P.box (period 3 x)), charge P.β j P.l U *
        reading P.u P.β P.l P.M P.i P.r P.d x t U ∂prior (P.box (period 3 x))).re)

end Station

end YMCS.Marked.Sewing
end

end

/- SeamTransferModel -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable {ρ c : ℝ}

namespace Station

set_option maxHeartbeats 500000 in
theorem finite_model (P : Station) (u₀ : P.valid) (q : 0 < P.polyZ j 1)
    (k : P.polyCost j ≤ c) : P.polyData j ∈ Slab.models c := by
  obtain ⟨v,w,p,g⟩ := u₀
  let N := dim 1 P.a P.b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row N)) P.l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N:=N) p j h)
  let f := detector P.a P.b P.r P.d P.u P.β P.l P.M P.i
  have u : Continuous f := detector_cont
  obtain ⟨A,e,y⟩ := encode_symmetric T (sides N) u (detector_symm v w)
  let B := T.heat (sides N) ^ (P.r+1)
  have pos : B.PosSemidef := (T.positive (μ:=sides N)).pow _
  have tr (n : ℕ) (h₁ : 0 < n) : (trace (B^n)).re = P.polyZ j n :=
    congrArg Complex.re (uniform_blank (a:=P.a) (b:=P.b) T n P.r h₁)
  have h₁ := tr 1 one_pos
  rw [pow_one] at h₁
  have b : P.ρ^2 * cost A ≤ c := by
    rw [pair_trace (a:=P.a) (b:=P.b) v w e y]
    exact k
  have r := scaled_model pos (h₁.symm ▸ q) y g b
  have z : Slab.matrixData ((P.ρ:ℂ) • B) ((P.ρ:ℂ) • A) = P.polyData j := by
    unfold Slab.matrixData polyData Slab.sample
    refine Prod.ext (funext fun n => ?_) (funext fun n => funext fun x => funext fun t => ?_)
    · exact (power_scale B P.ρ (n+1)).trans (congrArg (P.ρ^(n+1) * ·) (tr _ (Nat.succ_pos _)))
    exact (read_scale B A P.ρ t x).trans (congrArg (P.ρ^(period 3 x) * ·)
      (read_trace (a:=P.a) (b:=P.b) v w e x t))
  exact z ▸ r

end Station

end YMCS.Marked.Sewing
end

end

/- SeamTransferExpectation -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable {ρ c : ℝ}

theorem expectation_limit (v : 0 ≤ β) (l : ℕ) {f : Field N → ℂ} (h : Continuous f) :
    Tendsto (fun j => (∫ U : Field N, charge β j l U * f U ∂prior N).re)
      atTop (𝓝 ((Z N β l).re * (expectation β l f).re)) := by
  have y := strict_trace N v l
  have q : (Z N β l).re * (expectation β l f).re =
      (∫ U : Field N, density β l U * f U ∂prior N).re := by
    rw [← Complex.re_ofReal_mul,← y.1,expectation,mul_div_cancel₀ _ (by
      rw [y.1]; exact Complex.ofReal_ne_zero.mpr y.2.ne')]
  rw [q]
  apply (Complex.continuous_re.tendsto _).comp
  obtain ⟨c,b⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  have w : ∀ x, ‖f x‖ ≤ c := fun x => b x (Set.mem_univ _)
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ l‖ * c)
  · intro j
    have g : Continuous (charge (N:=N) β j l) :=
      ((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
        (dirac_continuous.matrix_det.pow l))
    exact (g.measurable.mul h.measurable).aestronglyMeasurable
  · exact ((dirac_continuous.matrix_det.pow l).norm.mul_const c).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [charge,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos v j U).le]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v _ _))
      (w _) (norm_nonneg _) (norm_nonneg _)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,charge]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _

end YMCS.Marked.Sewing
end

end

/- SeamTransferExact -/
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Sewing
open Torus Torus.Rigid Torus.Bridge WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Slab (traceRead slab word cost)
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {m n l r s j a b : ℕ} {β : ℝ} {N : Shape}
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] [Group X]
    [MeasurableSpace G] [MeasurableSpace X] {ν : Measure G} {μ : Measure X}
    {W : Open X G J ν} {T : Gate W I}
    {A B : Mat I} {f : Patch X G m → ℂ} {g : Patch X G n → ℂ}

variable [CompactSpace X] [CompactSpace G] [IsTopologicalGroup X] [IsTopologicalGroup G]
    [BorelSpace X] [BorelSpace G] [SecondCountableTopology X] [SecondCountableTopology G]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsHaarMeasure] [ν.IsHaarMeasure]

open ThermalRigidity (period width)
variable {t : ℝ}

variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}
variable {D : Gate (model p j h) I}

open Chart (dim height)
open LengthChange (rect count Port)
open LinkRP
variable {d : ℕ} {u : ℝ} {M : ℕ+} {i : Axis}

variable {H : AllMat (Row (dim 1 a b)) → Mat J} {e₀ : Amplifies (fun z => z^l) H}
variable {D₀ : Gate (model (N:=dim 1 a b) p j e₀) I}

variable {ρ c : ℝ}

namespace Station
variable (P : Station)

def sumZ (k : ℕ) := P.ρ^k * (Z (P.box k) P.β P.l).re

def expense := P.sumZ 2 * (expectation (N:=P.box 2) P.β P.l
  (pair P.u P.β P.l P.M P.i P.r P.d)).re

def data := Slab.sample P.sumZ (fun _ x t => P.sumZ (period 3 x) *
  (expectation (N:=P.box (period 3 x)) P.β P.l
    (reading P.u P.β P.l P.M P.i P.r P.d x t)).re)

lemma poly_limit (p : 0 ≤ P.β) :
    Tendsto P.polyCost atTop (𝓝 P.expense) := by
  unfold polyCost expense sumZ box
  rw [show (P.r+1)*2 = P.r+1+P.r+1 by omega,mul_assoc]
  exact (expectation_limit p P.l pair_cont).const_mul _

lemma data_converges (p : 0 ≤ P.β) :
    Tendsto P.polyData atTop (𝓝 P.data) := by
  rw [Slab.data_limit]
  constructor
  · intro n
    exact ((Complex.continuous_re.tendsto _).comp
      (charge_limit p P.l (P.box (n+1)))).const_mul (P.ρ^(n+1))
  intro n x t
  simp only [polyData,Slab.sample,data,sumZ,mul_assoc]
  exact (expectation_limit p P.l reading_cont).const_mul _

theorem exact_model (v : P.valid) (b : P.expense < c) :
    P.data ∈ Slab.admissible c := by
  have p := v.2.2.1
  have z : Tendsto (fun j => P.polyZ j 1) atTop (𝓝 (Z (P.box 1) P.β P.l).re) :=
    (Complex.continuous_re.tendsto _).comp (charge_limit p P.l _)
  apply Slab.close_models (P.data_converges p)
  filter_upwards [z.eventually (lt_mem_nhds (strict_trace _ p _).2),
    (P.poly_limit p).eventually (gt_mem_nhds b)] with j q k
  exact subset_closure (P.finite_model v (j:=j) q (le_of_lt k))

end Station

end YMCS.Marked.Sewing
end

end

/- SlabOrbitPanel -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}

structure Frame where
  t : ℝ
  x : ℝ
  y : ℝ
  tp : 0 < t
  xp : 0 < x
  yp : 0 < y

variable (B : Frame)

def ticks (x : ℝ) (w : Mesh 1) := LengthChange.slots x w.a
def centre (w : Mesh 1) := ticks (B.t/2) w + 1
def duration (w : Mesh 1) := centre B w + centre B w + 1
def size (k : ℕ) : Period := ![B.x,B.y,(k:ℝ)*B.t]

lemma ticks_big (x : ℝ) (w : Mesh 1) : 2 ≤ ticks x w := by
  unfold ticks LengthChange.slots LengthChange.side
  omega

lemma long (w : Mesh 1) : 3 ≤ centre B w :=
  Nat.succ_le_succ (ticks_big _ _)

lemma duration_big (w : Mesh 1) : 2 ≤ duration B w := by
  have := long B w
  unfold duration
  omega

lemma valid_size (h : 0 < k) : size B k ∈ sizes := by
  intro i
  fin_cases i
  · exact B.xp
  · exact B.yp
  exact mul_pos (Nat.cast_pos.mpr h) B.tp

def grid (h : 0 < k) (w : Mesh 1) : Mesh 1 :=
  { w with sides := dim (duration B w*k) (ticks B.x w) (ticks B.y w)
           counts := by
             intro i
             have u := Nat.le_mul_of_pos_right (duration B w) h
             have v := duration_big B w
             have p := ticks_big B.x w
             have q := ticks_big B.y w
             fin_cases i <;> simp [dim,Chart.length] <;> omega }

end YMCS.Marked.Orbit
end

end

/- SlabOrbitApproach -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)

lemma ticks_limit (z : Tendsto Mesh.a G (𝓝 0)) (p : 0 < x) :
    Tendsto (fun w => w.a * (ticks x w:ℝ)) G (𝓝 x) :=
  LengthChange.slots_limit (D:=id) z p tendsto_const_nhds

lemma centre_limit (z : Tendsto Mesh.a G (𝓝 0)) :
    Tendsto (fun w => w.a * (centre B w:ℝ)) G (𝓝 (B.t/2)) := by
  simpa only [centre,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_zero] using
    (ticks_limit z (half_pos B.tp)).add z

lemma duration_limit (z : Tendsto Mesh.a G (𝓝 0)) :
    Tendsto (fun w => w.a * (duration B w:ℝ)) G (𝓝 B.t) := by
  have v := centre_limit B z
  simpa only [duration,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_zero,add_halves] using
    (v.add v).add z

lemma multi_limit (z : Tendsto Mesh.a G (𝓝 0)) (k : ℕ) :
    Tendsto (fun w => w.a * ((duration B w*k:ℕ):ℝ)) G (𝓝 (k*B.t)) := by
  refine ((duration_limit B z).const_mul (k:ℝ)).congr fun w => ?_
  push_cast
  ring

lemma multi_big (h : 0 < k) (w : Mesh 1) : 2 ≤ duration B w*k :=
  (duration_big B w).trans (Nat.le_mul_of_pos_right _ h)

lemma grid_limit (z : Tendsto Mesh.a G (𝓝 0)) (h : 0 < k) :
    Tendsto (grid B h) G (LengthChange.base (size B k)) := by
  let T : Arm (id : Mesh 1 → Mesh 1) G :=
    ⟨fun w => duration B w*k,multi_big B h,_,mul_pos (Nat.cast_pos.mpr h) B.tp,multi_limit B z k⟩
  exact rect_limit T (LengthChange.regular (D:=id) z B.xp) (LengthChange.regular (D:=id) z B.yp) z

end YMCS.Marked.Orbit
end

end

/- SlabOrbitStation -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)

def factor (l : ℕ) (w : Mesh 1) :=
  Real.exp (-(Vacuum.Forest.count (dim (duration B w) (ticks B.x w) (ticks B.y w)):ℝ) *
    Stress.offset w l)

def patch (l : ℕ) (j : Axis) (w : Mesh 1) : Station :=
  ⟨ticks B.x w,ticks B.y w,centre B w + centre B w,centre B w,
    w.a,beta 1 w.a,l,w.ref,j,factor B l w⟩

lemma patch_valid (l : ℕ) (j : Axis) (w : Mesh 1) :
    (patch B l j w).valid := ⟨long B w,rfl,(beta_pos w).le,Real.exp_pos _⟩

lemma scaled_sum (l : ℕ) (j : Axis) (w : Mesh 1) (h : 0 < k) :
    (patch B l j w).sumZ k =
    Real.exp (Stress.panel w l (duration B w*k) (ticks B.x w) (ticks B.y w)) := by
  have d : 0 < duration B w := lt_of_lt_of_le (by decide : 0 < 2) (duration_big _ _)
  change (factor B l w)^k * (Z (dim (duration B w*k) (ticks B.x w) (ticks B.y w))
    (beta 1 w.a) l).re = _
  rw [factor,Stress.panel,ShortTrace.normalized,← Real.exp_nat_mul,
    sub_eq_add_neg,add_comm,Real.exp_add,Real.exp_log (strict_trace _ (beta_pos w).le _).2,
    LengthChange.volume _ _ _ (mul_pos d h),LengthChange.volume _ _ _ d]
  push_cast
  congr 2
  ring

end YMCS.Marked.Orbit
end

end

/- SlabOrbitHeat -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)

def sums (P : Period → ℝ) (k : ℕ) :=
  Real.exp (Stress.rect P (k*B.t) B.x B.y)

lemma padded_sums (r : Stress.Regular P) : ∃ X, Padded (sums B P) X ∧ 0 < X 0 := by
  obtain ⟨X,h⟩ := r.trace.lists B.xp B.yp
  have a := Five.Exterior.heat_scale h B.tp
  exact ⟨_,Stress.integer_list a,a.top⟩

lemma trace_limit (f : Replicas.Profile l P) (z : Tendsto Mesh.a G (𝓝 0)) (h : 0 < k) :
    Tendsto (fun w => (patch B l j w).sumZ k) G (𝓝 (sums B P k)) := by
  have q := Stress.panel_limit (Q:=id) (M:=ticks B.x) (J:=ticks B.y)
    f z B.xp B.yp (ticks_limit z B.xp) (ticks_limit z B.yp)
  exact (q _ (mul_pos (Nat.cast_pos.mpr h) B.tp) _ (multi_limit B z k)).rexp.congr
    fun w => (scaled_sum B l j w h).symm

end YMCS.Marked.Orbit
end

end

/- SlabOrbitMarks -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)

structure Marks (k n : ℕ) where
  slot : Fin n → ℕ
  fits : ∀ i, slot i < k
  inj : Function.Injective slot

def offset (A : Marks k n) (w : Mesh 1) (i : Fin n) :=
  centre B w + duration B w*A.slot i

def probe (h : 0 < k) (A : Marks k n) (w : Mesh 1) : Observation 1 n :=
  ⟨grid B h w,fun i => atTime _ (offset B A w i),fun _ _ => 0⟩

def phase (A : Marks k n) (i : Fin n) : ℝ :=
  ((A.slot i:ℝ)+1/2) / k

def sampleSet (A : Marks k n) : Samples n :=
  (size B k,fun i j => if j = 2 then phase A i else 0)

lemma phase_range (A : Marks k n) (i : Fin n) :
    0 < phase A i ∧ phase A i < 1 := by
  have h := A.fits i
  have v : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have b : (A.slot i:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
  exact ⟨by unfold phase;positivity,(div_lt_one v).mpr (by linarith)⟩

lemma separated_marks (h : 0 < k) (A : Marks k n) : sampleSet B A ∈ separated n := by
  refine ⟨valid_size B h,fun i j ne => ⟨2,fun m e => ?_⟩⟩
  simp only [sampleSet,if_true] at e
  have a := phase_range A i
  have b := phase_range A j
  have u : -1 < (m:ℝ) := by linarith
  have v : (m:ℝ) < 1 := by linarith
  have u' : -1 < m := by exact_mod_cast u
  have v' : m < 1 := by exact_mod_cast v
  rw [show m = 0 by omega,Int.cast_zero,sub_eq_zero] at e
  unfold phase at e
  have t := (div_left_inj' (show (k:ℝ) ≠ 0 from (Nat.cast_pos.mpr h).ne')).mp e
  exact ne (A.inj (Nat.cast_injective (R:=ℝ) (add_right_cancel t)))

end YMCS.Marked.Orbit
end

end

/- SlabOrbitFraction -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)

lemma fits (w : Mesh 1) (i : Fin n) : offset B A w i < duration B w*k := by
  have u := Nat.mul_le_mul_left (duration B w) (A.fits i)
  rw [Nat.mul_succ] at u
  have v : centre B w < duration B w := by unfold duration;omega
  unfold offset
  omega

lemma fraction (h : 0 < k) (w : Mesh 1) (i : Fin n) :
    (sample (probe B h A w)).2 i 2 =
      (w.a * (offset B A w i:ℝ)) / (w.a * ((duration B w*k:ℕ):ℝ)) := by
  have e : ((grid B h w).sides 2).val = duration B w*k :=
    height (ticks B.x w) (ticks B.y w) ((show 0 < 2 by decide).trans_le (multi_big B h w))
  simp only [Torus.sample,probe,at_time,ZMod.val_natCast_of_lt (e.symm ▸ fits B A w i :
    offset B A w i < ((grid B h w).sides 2).val),Int.cast_zero,add_zero,e]
  rw [mul_div_mul_left _ _ w.pos.ne']

lemma fraction_limit (z : Tendsto Mesh.a G (𝓝 0)) (h : 0 < k) (i : Fin n) :
    Tendsto (fun w => (sample (probe B h A w)).2 i 2) G (𝓝 (phase A i)) := by
  simp_rw [fraction]
  have e : phase A i = (B.t/2 + A.slot i*B.t)/(k*B.t) := by
    unfold phase
    have := B.tp
    have h₁ : 0 < (k:ℝ) := Nat.cast_pos.mpr h
    field_simp
    ring
  rw [e]
  refine ((centre_limit B z).add (multi_limit B z (A.slot i)) |>.div (multi_limit B z k)
    (mul_pos (Nat.cast_pos.mpr h) B.tp).ne').congr fun w => ?_
  simp only [offset,Nat.cast_add,mul_add,Pi.div_apply]

end YMCS.Marked.Orbit
end

end

/- SlabOrbitLocations -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)

lemma probe_limit (z : Tendsto Mesh.a G (𝓝 0)) (h : 0 < k) :
    Tendsto (probe B h A) G (approach fieldNode (sampleSet B A)) := by
  have g : Tendsto (fun w => thermalNode (grid B h w)) G (𝓝 (0,size B k)) :=
    tendsto_comap_iff.mp (grid_limit B z h)
  refine tendsto_comap_iff.mpr (g.fst_nhds.prodMk_nhds
    (g.snd_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr fun j => ?_)))
  change Tendsto (fun w => (sample (probe B h A w)).2 i j) G
    (𝓝 (if j = 2 then phase A i else 0))
  split
  · subst j
    exact fraction_limit B A z h i
  rename_i e
  simp only [Torus.sample,probe,atTime,Pi.single_eq_of_ne e,ZMod.val_zero,Nat.cast_zero,
    Int.cast_zero,zero_div,add_zero]
  exact tendsto_const_nhds

def centered (l : ℕ) (j : Axis) (o : Observation 1 n) (S : Finset (Fin n)) :=
  localRead l (fun _ => diag j) (subObs o (slots S))

theorem centered_limits (v : SeparatedProducts l) (h : 0 < k) (j : Axis) :
    ∃ C : Finset (Fin n) → ℂ, ∀ S, Tendsto (fun o => centered l j o S)
      (approach fieldNode (sampleSet B A)) (𝓝 (C S)) := by
  exact Classical.axiomOfChoice fun S =>
    (((high_iff _).mpr v _ (fun _ => diag j)).project (slots S)) _ (separated_marks B h A)

end YMCS.Marked.Orbit
end

end

/- SlabOrbitShift -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)

def test (l : ℕ) (j : Axis) (t : ℝ) (o : Observation 1 n) :=
  prodMean (beta 1 o.grid.a) l (fun i U => (t:ℂ) +
    Q o.grid.a (beta 1 o.grid.a) l o.grid.ref (diag j) (o.node i) U)

def evaluate (C : Finset (Fin n) → ℂ) (t : ℂ) := assemble 1 C (fun _ => -t)

lemma add_shift (a b c d e : ℂ) :
    e + (a-c)/d = (a-b)/d - -(e + (b-c)/d) := by ring

theorem shifted (l : ℕ) (j : Axis) (t : ℝ) (o : Observation 1 n) :
    test l j t o = evaluate (centered l j o) ((t:ℂ) + oneDiag l j o.grid) := by
  let f := fun i => localQ o.grid.a (beta 1 o.grid.a) l (diag j) (o.node i)
  have hf (i) : Continuous (f i) :=
    ((Y_continuous _ _ _).sub continuous_const).div_const _
  refine Eq.trans ?_ (add_const f hf (fun _ => -((t:ℂ)+oneDiag l j o.grid)) (beta 1 o.grid.a) (l:ℤ))
  unfold test
  apply congrArg (prodMean (N:=o.grid.sides) (n:=n) (beta 1 o.grid.a) l)
  funext i U
  simp only [f,localQ,Q,oneDiag,single]
  rw [target_const _ _ _ (o.node i) 0]
  exact add_shift _ _ _ _ _

end YMCS.Marked.Orbit
end

end

/- SlabOrbitPolynomial -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)

lemma test_limit {C : Finset (Fin n) → ℂ} (h : 0 < k)
    (v : ∀ S, Tendsto (fun o => centered l j o S) (approach fieldNode (sampleSet B A)) (𝓝 (C S)))
    (z : Tendsto Mesh.a G (𝓝 0))
    (q : Tendsto (fun w => oneDiag l j (grid B h w)) G (𝓝 (s:ℂ))) (t : ℝ) :
    Tendsto (fun w => test l j t (probe B h A w)) G (𝓝 (evaluate C ((t+s:ℝ):ℂ))) := by
  have m (S : Finset (Fin n)) := (v S).comp (probe_limit B A z h)
  rw [Complex.ofReal_add]
  unfold evaluate
  exact (assemble_limit tendsto_const_nhds m (fun _ => (q.const_add (t:ℂ)).neg)).congr
    fun w => (shifted _ _ _ _).symm

theorem common_test (h : 0 < k) (v : SeparatedProducts l) (j : Axis) :
    ∃ C : ℝ → ℝ, ∀ {G : Filter (Mesh 1)}, Tendsto Mesh.a G (𝓝 0) →
      ∀ s : ℝ, Tendsto (fun w => oneDiag l j (grid B h w)) G (𝓝 (s:ℂ)) →
        ∀ t : ℝ, Tendsto (fun w => (test l j t (probe B h A w)).re) G (𝓝 (C (t+s))) := by
  obtain ⟨C,c⟩ := centered_limits B A v h j
  exact ⟨fun t => (evaluate C t).re,fun z _ q t =>
    (Complex.continuous_re.tendsto _).comp (test_limit B A h c z q t)⟩

end YMCS.Marked.Orbit
end

end

/- SlabOrbitPrice -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)

def twin : Marks 2 2 := ⟨Fin.val,Fin.isLt,Fin.val_injective⟩

lemma cost_eq (w : Mesh 1) (l : ℕ) (j : Axis) :
    (patch B l j w).expense =
      (patch B l j w).sumZ 2 * (test l j 0 (probe B (by decide) twin w)).re := by
  simp only [Station.expense,test,prodMean,Fin.prod_univ_two,Complex.ofReal_zero,zero_add,
    probe,offset,twin,Fin.val_zero,Fin.val_one,mul_zero,mul_one,add_zero]
  rfl

def gaps (a : Fin (n+1) → ℕ) : Marks (period 3 a) (n+1) where
  slot := Sewing.start a
  fits i := by have := Sewing.before a i; omega
  inj := by
    intro i j h
    rcases lt_trichotomy i j with q|q|q
    · have := Sewing.order a q
      omega
    · exact q
    have := Sewing.order a q
    omega

lemma positive_period (a : Fin (n+1) → ℕ) : 0 < period 3 a :=
  lt_of_lt_of_le (by decide) (Sewing.period_big a)

lemma read_eq (w : Mesh 1) (l : ℕ) (j : Axis) (a : Fin (n+1) → ℕ) (t : ℝ) :
    (patch B l j w).data.2 n a t =
      (patch B l j w).sumZ (period 3 a) *
        (test l j t (probe B (positive_period a) (gaps a) w)).re := rfl

end YMCS.Marked.Orbit
end

end

/- SlabOrbitControls -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

def tracksMean (l : ℕ) (j : Axis) (G : Filter (Mesh 1)) (g : ℕ → ℝ) :=
  ∀ k (h : 0 < k), Tendsto (fun w => oneDiag l j (grid B h w)) G (𝓝 (g k:ℂ))

theorem cost_limit (f : Replicas.Profile l P) (v : SeparatedProducts l)
    (z : Tendsto Mesh.a G (𝓝 0)) (u : tracksMean B l j G g) :
    ∃ c : ℝ, ∀ᶠ w in G, (patch B l j w).expense < c := by
  have p : 0 < 2 := by decide
  obtain ⟨C,e⟩ := common_test B twin p v j
  have a := (trace_limit B (j:=j) f z p).mul (e z _ (u _ p) 0)
  have b := a.eventually (gt_mem_nhds (lt_add_one _))
  exact ⟨_,b.mono fun w h => by rw [cost_eq];exact h⟩

def matching (l : ℕ) (j : Axis) (P : Period → ℝ) (C : Slab.Readings) :=
  ∀ {G : Filter (Mesh 1)} {g : ℕ → ℝ}, Tendsto Mesh.a G (𝓝 0) →
    tracksMean B l j G g → Tendsto (fun w => (patch B l j w).data) G
      (𝓝 (Slab.sample (sums B P) (Slab.translated C g)))

end YMCS.Marked.Orbit
end

end

/- SlabOrbitPassage -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

theorem shared_readings (f : Replicas.Profile l P) (v : SeparatedProducts l) (j : Axis) :
    ∃ C, matching B l j P C := by
  choose D u using fun (n : ℕ) (a : Fin (n+1) → ℕ) =>
    common_test B (gaps a) (positive_period a) v j
  refine ⟨fun n a t => sums B P (period 3 a) * D n a t,?_⟩
  intro G g z h
  apply Slab.data_limit.mpr
  refine ⟨fun n => trace_limit B (j:=j) f z (Nat.succ_pos n),?_⟩
  intro n a t
  have p := positive_period a
  exact ((trace_limit B (j:=j) f z p).mul (u n a z _ (h _ p) t)).congr
    fun w => (read_eq B w l j a t).symm

theorem admitted [G.NeBot] {C : Slab.Readings}
    (f : Replicas.Profile l P) (v : SeparatedProducts l) (z : Tendsto Mesh.a G (𝓝 0))
    (h : tracksMean B l j G g) (w : matching B l j P C) :
    ∃ c, Slab.sample (sums B P) (Slab.translated C g) ∈ Slab.admissible c := by
  obtain ⟨c,b⟩ := cost_limit B f v z h
  exact ⟨c,Slab.close_models (w z h) (b.mono fun q e =>
    Station.exact_model _ (patch_valid B l j q) e)⟩

end YMCS.Marked.Orbit
end

end

/- SlabOrbitTurn -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

def turn (j : Axis) (L : Period) : Period :=
  if j = 0 then L else if j = 1 then L ∘ cyc else (L ∘ cyc) ∘ cyc

lemma permutes :
    Tendsto (permuteMesh (R:=1)) (LengthChange.base L) (LengthChange.base (L ∘ cyc)) := by
  have t : Tendsto thermalNode (LengthChange.base L) (𝓝 (0,L)) := tendsto_comap
  exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp t.snd_nhds (cyc j)))

lemma rotate_mean (u : LengthChange.solves l U W) (h : L ∈ sizes)
    {Q : Mesh 1 → Mesh 1} (q : Tendsto Q G (LengthChange.base L))
    (p : Tendsto (fun w => (Q w).a) G U) (j : Axis) :
    Tendsto (fun w => oneDiag l j (Q w)) G (𝓝 (W (turn j L):ℂ)) := by
  have step {L : Period} (z : L ∈ sizes) {R : Mesh 1 → Mesh 1}
      (v : Tendsto R G (LengthChange.base L)) (e : Tendsto (fun w => (R w).a) G U) :
      Tendsto (fun w => oneDiag l 0 (R w)) G (𝓝 (W L:ℂ)) :=
    ((u L z).comp (tendsto_inf.mpr ⟨v,tendsto_comap_iff.mpr e⟩)).ofReal.congr fun w => first_real _ _
  fin_cases j
  · exact step h q p
  · exact (step (fun i => h (cyc i)) (permutes.comp q) p).congr fun w =>
      cycle_one _ 0 _
  exact (step (fun i => h (cyc (cyc i))) (permutes.comp (permutes.comp q)) p).congr fun w =>
    (cycle_one _ 0 _).trans (cycle_one _ (cyc 0) _)

end YMCS.Marked.Orbit
end

end

/- SlabOrbitGeometry -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

lemma choose_frame (h : L ∈ sizes) (j : Axis) (p : 0 < t) :
    ∃ (B : Frame) (i : Axis), ∀ k : ℕ, turn i (size B k) = onAxis L j (t*k) := by
  fin_cases j
  · refine ⟨⟨t,L 1,L 2,p,h 1,h 2⟩,2,fun k => ?_⟩
    rw [mul_comm t]
    funext j
    fin_cases j <;> rfl
  · refine ⟨⟨t,L 2,L 0,p,h 2,h 0⟩,1,fun k => ?_⟩
    rw [mul_comm t]
    funext j
    fin_cases j <;> rfl
  refine ⟨⟨t,L 0,L 1,p,h 0,h 1⟩,0,fun k => ?_⟩
  rw [mul_comm t]
  funext j
  fin_cases j <;> rfl

lemma realize_mean (h : LengthChange.cluster l W) (j : Axis) :
    ∃ G : Filter (Mesh 1), G.NeBot ∧ Tendsto Mesh.a G (𝓝 0) ∧
      tracksMean B l j G (fun k => W (turn j (size B k))) := by
  obtain ⟨a,p,u⟩ := h
  let U := map a atTop
  let G := LengthChange.base LengthChange.unitBox ⊓ comap Mesh.a U
  have d : LengthChange.unitBox ∈ sizes := fun _ => one_pos
  have z : Tendsto Mesh.a G (𝓝 0) := (show Tendsto thermalNode (LengthChange.base LengthChange.unitBox)
    (𝓝 (0,LengthChange.unitBox)) from tendsto_comap).fst_nhds.mono_left inf_le_left
  have w : Tendsto Mesh.a G U := tendsto_comap.mono_left inf_le_right
  refine ⟨G,LengthChange.realizable d (show U ≤ 𝓝[>] 0 from p),z,fun k t => ?_⟩
  exact rotate_mean u (valid_size B t) (grid_limit B z t) w j

end YMCS.Marked.Orbit
end

end

/- SlabOrbitReduction -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

theorem row_input (v : SeparatedProducts l) : Slab.rowInput l := by
  intro L h j t p
  obtain ⟨B,i,e⟩ := choose_frame h j p
  obtain ⟨P,r,f⟩ := Stress.actual l
  obtain ⟨X,d,q⟩ := padded_sums B r
  obtain ⟨C,c⟩ := shared_readings B f v i
  refine ⟨X,sums B P,C,d,q,fun W w => ?_⟩
  obtain ⟨G,g,z,m⟩ := realize_mean B w i
  simp only [e] at m
  exact admitted B f v z m c

theorem centered_suffices {g R : ℝ} {k : ℤ} (a : 0 < g) (b : 0 < R)
    (v : SeparatedProducts k.natAbs) : FixedTorusLimit g k R :=
  Slab.spectral_construction a b v (Slab.row_representation (row_input v))

theorem centered_criterion {g R : ℝ} (k : ℤ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ SeparatedProducts k.natAbs :=
  ⟨fun h => ((reduced_abs k a b).mp h).2,centered_suffices a b⟩

end YMCS.Marked.Orbit
end

end

/- SlabOrbitCriterion -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Orbit
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace Torus.Bridge
open Chart (dim height)
open Stencil Replicas Shell.Unpaired
open Sewing (Station atTime at_time)
open ThermalRigidity (period onAxis)
open Cyclic
variable {j : Axis} {m n k l : ℕ} {s x y t : ℝ} {L : Period}
variable {G : Filter (Mesh 1)} {U : Filter ℝ} {W P : Period → ℝ}
variable (B : Frame)
variable (A : Marks k n)
variable {g : ℕ → ℝ}

theorem recover_first (v : SeparatedProducts l) : FirstEstimate l := by
  have w : SeparatedProducts (Int.natAbs (l:ℤ)) := by simpa only [Int.natAbs_natCast]
  exact ((clover_criterion _ one_pos one_pos).mp (centered_suffices one_pos one_pos w)).1

theorem squares_only {g R : ℝ} (k : ℤ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ BoxSquare.SquareTests (k.natAbs:ℤ) :=
  (centered_criterion k a b).trans (BoxSquare.square_iff _)

theorem sequence_only {g R : ℝ} (k : ℤ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ OuterSquares.SingleSequence (k.natAbs:ℤ) :=
  (centered_criterion k a b).trans (OuterSquares.products_single_sequence _)

end YMCS.Marked.Orbit
end

end
