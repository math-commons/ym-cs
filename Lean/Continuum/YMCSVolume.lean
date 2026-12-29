import YMCSOrbit

/- HeatDefectPair -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

def element (t : ℝ) (i j : Fin R.size) := ((t:ℂ) • R.T + R.M) i j

lemma transpose (t : ℝ) (i j : Fin R.size) : element R t j i = conj (element R t i j) := by
  have h : R.M j i = conj (R.M i j) := by
    exact (congrArg (fun A => A j i) R.herm.eq).symm
  simp only [element,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,h,map_add,map_mul,Complex.conj_ofReal,
    Slab.FiniteRow.T,Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
  simp [e,Ne.symm e]

lemma different {i j : Fin R.size} (h : i ≠ j) (t : ℝ) : element R t i j = R.M i j := by
  simp [element,Slab.FiniteRow.T,h]

def raw (a b : ℕ) (t : ℝ) :=
  ∑ i, ∑ j, R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R t i j‖^2

def gaps (a b : ℕ) : Fin (1+1) → ℕ := ![a,b]

lemma diagonal_entry (i j : Fin R.size) (t : ℝ) (a b : ℕ) :
    (slab R.T R.M t a i j * slab R.T R.M t b j i).re =
      R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R t i j‖^2 := by
  rw [Slab.slab_entry,Slab.slab_entry]
  change (_ * element R t i j * (_ * element R t j i)).re = _
  rw [transpose R t i j,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.ofReal_re]

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectTrace -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

lemma compute_trace (a b : ℕ) (t : ℝ) : traceRead R.T R.M (gaps a b) t = raw R a b t := by
  rw [traceRead,Slab.head,Slab.head]
  simp only [show Slab.word (fun i : Fin 0 =>
      slab R.T R.M t (gaps a b i.succ.succ)) = 1 by simp [Slab.word], Matrix.mul_one]
  change (trace (slab R.T R.M t a * slab R.T R.M t b)).re = _
  simp only [raw,Matrix.trace,diag_apply,Matrix.mul_apply,Complex.re_sum,diagonal_entry]

def spread (f : ℕ → ℝ) (m q : ℕ) :=
  2 * (f m * f (m+q+q) - f (m+q)^2)

def weight (m q : ℕ) (i j : Fin R.size) : ℝ :=
  R.E i ^ m * R.E j ^ m * (R.E i ^ q - R.E j ^ q)^2

lemma weight_nonneg (m q : ℕ) (i j : Fin R.size) : 0 ≤ weight R m q i j :=
  mul_nonneg (mul_nonneg (pow_nonneg (R.pos _) _) (pow_nonneg (R.pos _) _)) (sq_nonneg _)

lemma factor (x y : ℝ) (m q : ℕ) :
    x^m * y^m * (x^q-y^q)^2 =
      x^(m+q+q)*y^m + x^m*y^(m+q+q) - 2*(x^(m+q)*y^(m+q)) := by
  simp only [pow_add]
  ring

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectSpread -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

lemma factor_sum (m q : ℕ) :
    ∑ i, ∑ j, weight R m q i j = spread R.sums m q := by
  simp only [spread,Slab.FiniteRow.sums,weight,factor,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

lemma weight_bound (m q : ℕ) (i j : Fin R.size) :
    weight R m q i j ≤ spread R.sums m q := by
  rw [← factor_sum]
  exact (single_le_sum (f:=weight R m q i) (fun _ _ => weight_nonneg R _ _ _ _) (mem_univ j)).trans
    (single_le_sum (f:=fun i => ∑ j, weight R m q i j)
      (fun i _ => sum_nonneg fun j _ => weight_nonneg R _ _ i j) (mem_univ i))

lemma scalar_step (a b m q : ℕ) (x y u : ℝ) :
    x^(a+m+2*q+2)*y^(b+m+2)*u -
      2*(x^(a+m+q+2)*y^(b+m+q+2)*u) + x^(a+m+2)*y^(b+m+2*q+2)*u =
    x^m*y^m*(x^q-y^q)^2 * (x^(a+2)*y^(b+2)*u) := by
  simp only [two_mul,pow_add]
  ring

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectRaw -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

lemma scalar_bound (a b m q : ℕ) (s t : ℝ) (i j : Fin R.size) :
    weight R m q i j * (R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R s i j‖^2) ≤
    spread R.sums m q * (R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R t i j‖^2) := by
  have f : weight R m q i j * (R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R s i j‖^2) =
      weight R m q i j * (R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R t i j‖^2) := by
    by_cases e : i = j
    · subst j; simp [weight]
    rw [different _ e,different _ e]
  rw [f]
  exact mul_le_mul_of_nonneg_right (weight_bound R _ _ _ _)
    (mul_nonneg (mul_nonneg (pow_nonneg (R.pos _) _) (pow_nonneg (R.pos _) _)) (sq_nonneg _))

theorem raw_bound (a b m q : ℕ) (s t : ℝ) :
    raw R (a+m+2*q) (b+m) s - 2*raw R (a+m+q) (b+m+q) s +
        raw R (a+m) (b+m+2*q) s ≤
      spread R.sums m q * raw R a b t := by
  simp only [raw,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [scalar_step]
  exact scalar_bound R _ _ _ _ _ _ _ _

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectClosed -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

def read (Y : Slab.Data) (a b : ℕ) (s : ℝ) := Y.2 1 (gaps a b) s

def diff (Y : Slab.Data) (a b m q : ℕ) (s : ℝ) :=
  read Y (a+m+2*q) (b+m) s - 2*read Y (a+m+q) (b+m+q) s +
    read Y (a+m) (b+m+2*q) s

theorem closed_bound (a b m q : ℕ) (s t : ℝ) {c : ℝ} {Y : Slab.Data}
    (h : Y ∈ Slab.admissible c) :
    diff Y a b (m+1) q s ≤ spread Y.1 m q * read Y a b t := by
  let S : Set Slab.Data :=
    {D | diff D a b (m+1) q s ≤ spread D.1 m q * read D a b t}
  have z : IsClosed S := by
    apply isClosed_le
    · unfold diff read
      fun_prop
    unfold spread read
    fun_prop
  suffices k : Slab.models c ⊆ S from closure_minimal k z h
  rintro D ⟨⟨A,_⟩,rfl⟩
  simp only [S,Set.mem_setOf_eq,diff,read,Slab.rowData,Slab.sample,compute_trace,spread]
  have k := raw_bound A a b (m+1) q s t
  rw [spread,show m+1+q+q = m+q+q+1 by omega,show m+1+q=m+q+1 by omega] at k
  exact k

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectFinite -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

theorem station_bound (A : Sewing.Station) (w : A.valid) (a b q : ℕ) (h : 0 < m) (s t : ℝ) :
    diff A.data a b m q s ≤ spread A.sumZ m q * read A.data a b t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have f := closed_bound a b r q s t (A.exact_model w (lt_add_one _))
  unfold spread at *
  rw [show r+1+q+q = r+q+q+1 by omega,show r+1+q = r+q+1 by omega]
  exact f

lemma diag_real (l : ℕ) (i : Axis) (w : Mesh 1) :
    ((oneDiag l i w).re:ℂ) = oneDiag l i w := by
  apply Complex.conj_eq_iff_re.mp
  have h := Reversal.target_real (beta 1 w.a) l (diag i) (0 : Site (cube w.ref))
  unfold oneDiag single
  rw [map_div₀,map_sub,map_pow,Complex.conj_ofReal]
  exact congrArg (fun z => z / (w.a:ℂ)^3)
    (congrArg₂ (· - ·) (Reversal.target_real _ l (diag i) (0 : Site w.sides)) h)

lemma centered_eq (l : ℕ) (i : Axis) (o : Observation 1 n) :
    test l i (-(oneDiag l i o.grid).re) o = localRead l (fun _ => diag i) o := by
  unfold test localRead
  apply congrArg (prodMean (N:=o.grid.sides) (n:=n) (beta 1 o.grid.a) l)
  funext j U
  rw [Complex.ofReal_neg,diag_real,oneDiag,single,Q,localQ,
    target_const _ _ _ (o.node j) 0,← neg_div,← add_div]
  congr 1
  abel

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectAlign -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

def origin (B : Frame) (h : 0 < k) (A : Marks k n) (w : Mesh 1) : Observation 1 n :=
  ⟨grid B h w,fun c => atTime _ (Orbit.duration B w * A.slot c),fun _ _ => 0⟩

lemma local_slide {N : Shape} (l : ℕ) (β a : ℝ) (i : Axis) (x y : Site N) (U : Field N) :
    localQ a β l (diag i) x (slide y U) = localQ a β l (diag i) (x+y) U := by
  rw [localQ,localQ,Y_slide,target_const _ _ _ x (x+y)]
  rfl

theorem relocate (h : 0 < k) (A : Marks k n) (w : Mesh 1) (l : ℕ) (i : Axis) :
    localRead l (fun _ => diag i) (origin B h A w) =
      localRead l (fun _ => diag i) (probe B h A w) := by
  let v := atTime (grid B h w).sides (centre B w)
  let f := fun U => ∏ c, localQ w.a (beta 1 w.a) l (diag i) ((origin B h A w).node c) U
  have hf : Continuous f := continuous_finsetProd _ fun _ _ =>
    ((Y_continuous _ _ _).sub continuous_const).div_const _
  refine (same_expectation (slide_law v) (fun U => density_slide _ U (beta 1 w.a) l) f hf).trans ?_
  unfold localRead prodMean
  apply congrArg (expectation (N:=(grid B h w).sides) (beta 1 w.a) l)
  funext U
  refine prod_congr rfl fun c _ => ?_
  simp only [local_slide,v,origin,probe,offset,Sewing.at_add,add_comm (Orbit.duration B w * A.slot c)]
  rfl

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectArrive -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

def fractions (B : Frame) (A : Marks k n) : Samples n :=
  (size B k,fun c j => if j = 2 then (A.slot c:ℝ)/k else 0)

lemma no_integer {u v : ℕ} (e : u < k) (f : v < k) (p : u ≠ v) (z : ℤ) :
    (u:ℝ) / k - (v:ℝ) / k ≠ z := by
  have l : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have u₁ : (u:ℝ) / k < 1 := (div_lt_one l).mpr (by exact_mod_cast e)
  have v₁ : (v:ℝ) / k < 1 := (div_lt_one l).mpr (by exact_mod_cast f)
  have u₀ : 0 ≤ (u:ℝ) / k := by positivity
  have v₀ : 0 ≤ (v:ℝ) / k := by positivity
  intro g
  have w : -1 < z := by exact_mod_cast (show -1 < (z:ℝ) by linarith)
  have b : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith)
  rw [show z=0 by omega,Int.cast_zero,sub_eq_zero] at g
  exact p (Nat.cast_injective (R:=ℝ) ((div_left_inj' l.ne').mp g))

lemma distinct (h : 0 < k) (A : Marks k n) : fractions B A ∈ separated n := by
  refine ⟨valid_size B h,fun c d e => ⟨2,?_⟩⟩
  simp only [fractions,if_true]
  exact no_integer (A.fits _) (A.fits _) (A.inj.ne e)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectZero -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

lemma coordinates (h : 0 < k) (A : Marks k n) (w : Mesh 1) :
    (Torus.sample (origin B h A w)).2 = (fractions B A).2 := by
  funext c j
  by_cases e : j = 2
  · subst j
    have ht : ((grid B h w).sides 2).val = Orbit.duration B w*k :=
      Bridge.Chart.height (ticks B.x w) (ticks B.y w) ((show 0 < 2 by decide).trans_le (multi_big B h w))
    have l : 0 < Orbit.duration B w := (show 0 < 2 by decide).trans_le (duration_big B w)
    have b : Orbit.duration B w * A.slot c < ((grid B h w).sides 2).val := by
      rw [ht]; exact Nat.mul_lt_mul_of_pos_left (A.fits c) l
    simp only [Torus.sample,origin,at_time,ZMod.val_natCast_of_lt b,ht,fractions,if_true,
      Int.cast_zero,add_zero]
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (show (Orbit.duration B w:ℝ) ≠ 0 from (Nat.cast_pos.mpr l).ne')]
  simp [Torus.sample,origin,fractions,e,atTime]

lemma origin_limit (z : Tendsto Mesh.a G (𝓝 0)) (h : 0 < k) (A : Marks k n) :
    Tendsto (origin B h A) G (approach fieldNode (fractions B A)) := by
  have g : Tendsto (fun w => thermalNode (grid B h w)) G (𝓝 (0,size B k)) :=
    tendsto_comap_iff.mp (grid_limit B z h)
  exact tendsto_comap_iff.mpr (g.fst_nhds.prodMk_nhds (g.snd_nhds.prodMk_nhds
    (tendsto_const_nhds.congr fun w => (coordinates B h A w).symm)))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectRealized -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

def shift (B : Frame) (l : ℕ) (i : Axis) (k : ℕ) (w : Mesh 1) :=
  if h : 0 < k then -(oneDiag l i (grid B h w)).re else 0

def locations (B : Frame) (a b : ℕ) := fractions B (Orbit.gaps (gaps a b))

lemma total_units (a b : ℕ) : period 3 (gaps a b) = a+b+6 := by
  rw [Sewing.count_period,Fin.sum_univ_two]
  simp only [gaps,Matrix.cons_val_zero,Matrix.cons_val_one]
  omega

lemma marks_diag (i : Axis) : marks (diag i) = fun _ => diag i := by
  funext j
  fin_cases j <;> rfl

theorem centered_trace (l : ℕ) (i : Axis) (w : Mesh 1) (a b : ℕ) :
    read (patch B l i w).data a b (shift B l i (period 3 (gaps a b)) w) =
    (patch B l i w).sumZ (period 3 (gaps a b)) *
      (localRead l (marks (diag i)) (origin B (positive_period (gaps a b))
        (Orbit.gaps (gaps a b)) w)).re := by
  have h := positive_period (gaps a b)
  rw [marks_diag,relocate,read,Orbit.read_eq,shift,dif_pos h]
  exact congrArg ((patch B l i w).sumZ _ * ·) (congrArg Complex.re
    (centered_eq l i (probe B h (Orbit.gaps (gaps a b)) w)))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectLimit -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

theorem pair_limit (z : Tendsto Mesh.a G (𝓝 0)) (f : Replicas.Profile l P)
    (h : RealizesPair l (diag i) Y) {d : ℕ} (e : a+b+6 = d) :
    Tendsto (fun w => read (patch B l i w).data a b (shift B l i d w)) G
      (𝓝 (sums B P d * (Y (locations B a b)).re)) := by
  have y := (total_units a b).trans e
  have r := positive_period (gaps a b)
  rw [← y]
  have w := (h.2 _ (distinct B r (Orbit.gaps (gaps a b)))).2.comp
    (origin_limit B z r (Orbit.gaps (gaps a b)))
  exact ((trace_limit B (j:=i) f z r).mul ((Complex.continuous_re.tendsto _).comp w)).congr
    fun t => (centered_trace B l i t a b).symm

lemma spread_limit (z : Tendsto Mesh.a G (𝓝 0)) (f : Replicas.Profile l P)
    (h : 0 < m) (i : Axis) (q : ℕ) :
    Tendsto (fun w => spread (patch B l i w).sumZ m q) G (𝓝 (spread (sums B P) m q)) := by
  have r := fun d (e : 0 < d) => trace_limit B (j:=i) f z e
  exact (((r m h).mul (r (m+q+q) (by omega))).sub ((r (m+q) (by omega)).pow 2)).const_mul 2

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectCompare -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

def three (B : Frame) (Y : Samples 2 → ℂ) (a b m q : ℕ) :=
  (Y (locations B (a+m+2*q) (b+m))).re - 2 * (Y (locations B (a+m+q) (b+m+q))).re +
    (Y (locations B (a+m) (b+m+2*q))).re

theorem comparison (f : Replicas.Profile l P) (h : RealizesPair l (diag i) Y)
    (a b q : ℕ) (hm : 0 < m) :
    sums B P (a+b+6+2*m+2*q) * three B Y a b m q ≤
      spread (sums B P) m q * (sums B P (a+b+6) * (Y (locations B a b)).re) := by
  let G := LengthChange.base LengthChange.unitBox ⊓ comap Mesh.a (𝓝[>] (0:ℝ))
  have u : LengthChange.unitBox ∈ sizes := fun _ => one_pos
  haveI : G.NeBot := LengthChange.realizable u le_rfl
  have z : Tendsto Mesh.a G (𝓝 0) := (show Tendsto thermalNode
    (LengthChange.base LengthChange.unitBox) (𝓝 (0,LengthChange.unitBox))
    from tendsto_comap).fst_nhds.mono_left inf_le_left
  let d := a+b+6+2*m+2*q
  have c (r s : ℕ) (w : r+s+6 = d) := pair_limit B (a:=r) (b:=s) z f h w
  have y := ((c (a+m+2*q) (b+m) (by unfold d;omega)).sub
    ((c (a+m+q) (b+m+q) (by unfold d;omega)).const_mul 2)).add
      (c (a+m) (b+m+2*q) (by unfold d;omega))
  have x := (spread_limit B z f hm i q).mul (pair_limit B (a:=a) (b:=b) z f h rfl)
  unfold three
  rw [mul_add,mul_sub,mul_left_comm _ 2]
  exact le_of_tendsto_of_tendsto y x (Eventually.of_forall fun w =>
    station_bound _ (patch_valid B l i w) a b q hm (shift B l i d w) (shift B l i (a+b+6) w))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectCube -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open LinkRP
open ObservableGap (curve)

def box (n : ℕ) : Frame :=
  ⟨1/9,2*half n,2*half n,by norm_num,
    mul_pos two_pos (CircleCubes.half_pos n),mul_pos two_pos (CircleCubes.half_pos n)⟩

def steps (n : ℕ) := 18*(n+6)

lemma physical (n : ℕ) : (steps n:ℝ) = 9*(2*half n) := by
  simp only [steps,half,depth]
  push_cast
  ring

lemma shape (n : ℕ) : size (box n) (steps n) = fun _ => 2*half n := by
  funext j
  fin_cases j
  · rfl
  · rfl
  change (steps n:ℝ)*(1/9) = _
  rw [physical]
  ring

lemma times (a b : ℕ) : Sewing.start (gaps a b) 0 = b+3 ∧
    Sewing.start (gaps a b) 1 = 0 := by
  simp [Sewing.start,Fin.sum_univ_two,gaps]

lemma diag_sign (i : Axis) : signs (labels (diag i)) = 1 := by
  simp [signs,labels,Half.parity,Cyclic.diag]

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectSample -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

lemma cube_point {a b n j : ℕ} (e : a+b+6 = steps n) (w : b = 9*j) :
    locations (box n) a b = CircleCubes.point n j := by
  apply Prod.ext
  · change size (box n) (period 3 (gaps a b)) = _
    rw [total_units,e,shape]
    rfl
  funext i d
  change (if d = 2 then (Sewing.start (gaps a b) i:ℝ) / period 3 (gaps a b) else 0) =
    if i = 0 ∧ d = 2 then CircleCubes.fraction n j else 0
  rw [total_units,e]
  fin_cases i
  · rw [show (⟨0,by decide⟩ : Fin 2) = 0 by rfl,(times a b).1]
    by_cases h : d = 2
    · simp only [h,true_and,if_true,CircleCubes.fraction,physical,w]
      have := CircleCubes.half_pos n
      push_cast
      field_simp
      ring
    simp [h]
  simp [(times a b).2]

lemma cube_value {a b n j : ℕ} (e : a+b+6 = steps n) (w : b = 9*j) :
    (Y (locations (box n) a b)).re = row (diag i) Y n j := by
  rw [cube_point e w,TimeDifferences.row,CircleCubes.covariance,diag_sign,one_mul]

def slack (n m : ℕ) := steps n - 18*m - 24

lemma fits (h : m ≤ n) : slack n m+6+2*(9*m)+2*9 = steps n := by
  unfold slack steps;omega

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectBridge -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

lemma cube_three (h : m ≤ n) :
    three (box n) Y (slack n m) 0 (9*m) 9 = curve (TimeDifferences.row (Cyclic.diag i) Y n) m := by
  have p := fits h
  rw [three,curve]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (cube_value (i:=i) (j:=m) (n:=n) (by omega) (by omega))
      (congrArg ((2:ℝ) * ·) (cube_value (i:=i) (j:=m+1) (n:=n) (by omega) (by omega))))
    (cube_value (i:=i) (j:=m+2) (n:=n) (by omega) (by omega))

def early (Y : Samples 2 → ℂ) (n m : ℕ) :=
  (Y (locations (box n) (slack n m) 0)).re

theorem cubic (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : m ≤ n) (v : 0 < m) :
    sums (box n) P (steps n) * curve (TimeDifferences.row (Cyclic.diag i) Y n) m ≤
    spread (sums (box n) P) (9*m) 9 * (sums (box n) P (slack n m + 6) * early Y n m) := by
  have e := comparison (box n) f a (slack n m) 0 9 (by omega : 0 < 9*m)
  rw [Nat.add_zero, fits h,cube_three (i:=i) h] at e
  exact e

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectBulk -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

def adjust (f : ℕ → ℝ) (r : ℝ) (n : ℕ) := r^n * f n

lemma spread_adjust (f : ℕ → ℝ) (r : ℝ) (m q : ℕ) :
    spread (adjust f r) m q = r^(2*m+2*q) * spread f m q := by
  simp only [adjust,spread,two_mul,pow_add]
  ring

lemma invariant {f : ℕ → ℝ} {r : ℝ} (h : 0 < r)
    (e : b+2*m+2*q = a) (g : f a * x ≤ spread f m q * (f b * y)) :
    adjust f r a * x ≤ spread (adjust f r) m q * (adjust f r b * y) := by
  rw [spread_adjust,adjust,adjust,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left g (pow_nonneg h.le _))
  rw [← e,show b+2*m+2*q = b+(2*m+2*q) by omega,pow_add]
  exact le_of_eq (by ring)

def adjusted (P : Period → ℝ) (z : ℝ) (n : ℕ) :=
  LimitRank.Z (Stress.rect P) z (n * B.t) B.x B.y

lemma change_bulk (P : Period → ℝ) (z : ℝ) :
    adjusted B P z = adjust (sums B P) (Real.exp (-z * (B.t*B.x*B.y))) := by
  funext n
  rw [adjusted,LimitRank.Z,LimitRank.excess,adjust,sums,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectBound -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

lemma box_range {d ε : ℝ} (p : 0 < d) (q : ε ≤ d/2)
    (u : |x-d| ≤ ε) (v : |y-d| ≤ ε) :
    (d-ε)^2 ≤ x*y ∧ x*y ≤ (d+ε)^2 := by
  rw [abs_le] at u v
  have x₀ : 0 ≤ x := by linarith
  have y₀ : 0 ≤ y := by linarith
  rw [sq,sq]
  exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) x₀,
    mul_le_mul (by linarith) (by linarith) y₀ (by linarith)⟩

lemma spread_small {d ε : ℝ} {f : ℕ → ℝ} (p : 0 < d) (q : ε ≤ d/2)
    (u : |f m-d| ≤ ε) (v : |f (m+j)-d| ≤ ε) (w : |f (m+j+j)-d| ≤ ε) :
    |spread f m j| ≤ 8*d*ε := by
  have a := box_range p q u w
  have b := box_range p q v v
  rw [spread,abs_le]
  constructor <;> nlinarith

lemma normalized_estimate {d ε D S X Y E : ℝ} (p : 0 < d) (q : ε ≤ d/2)
    (hD : |D-d| ≤ ε) (hS : |S-d| ≤ ε) (hE : |E| ≤ 8*d*ε)
    (h : D*X ≤ E * (S*Y)) :
    X ≤ 32*d*ε*|Y| := by
  rw [abs_le] at hD hS
  have e : 0 ≤ ε := by linarith
  have s : |S| ≤ 2*d := abs_le.mpr ⟨by linarith,by linarith⟩
  apply le_of_mul_le_mul_left _ (show 0 < D by linarith)
  refine h.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_mul]
  refine (mul_le_mul hE (mul_le_mul_of_nonneg_right s (abs_nonneg Y))
    (by positivity) (by positivity)).trans ?_
  calc
    _ = d/2 * (32*d*ε*|Y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectPrices -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

lemma normalized_comparison (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : m ≤ n) (v : 0 < m) (z : ℝ) :
    adjusted (box n) P z (steps n) * curve (row (diag i) Y n) m ≤
    spread (adjusted (box n) P z) (9*m) 9 *
      (adjusted (box n) P z (slack n m + 6) * early Y n m) := by
  rw [change_bulk]
  exact invariant (Real.exp_pos _) (fits h) (cubic f a h v)

def probeTime (n : ℕ) := n/2

lemma near (n : ℕ) : probeTime n ≤ n ∧ n ≤ 2*probeTime n + 1 := by
  unfold probeTime
  omega

lemma grows : Tendsto probeTime atTop atTop :=
  tendsto_atTop.mpr fun m => (eventually_ge_atTop (2*m)).mono fun n h => by
    unfold probeTime
    omega

lemma spatial (n : ℕ) (h : 0 < probeTime n) :
    2*half n ∈ Set.Icc (probeTime n:ℝ) (20*probeTime n) := by
  have a : 2*(n+6) ≤ 20*probeTime n := by have := near n; omega
  have b : probeTime n ≤ 2*(n+6) := by have := near n; omega
  unfold half depth
  constructor
  · exact_mod_cast b
  exact_mod_cast a

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectControl -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

lemma endpoints (p : 0 < probeTime n) :
    9*probeTime n + 9 + 9 ≤ slack n (probeTime n) + 6 ∧
    slack n (probeTime n) + 6 ≤ steps n ∧ steps n ≤ 180*probeTime n := by
  have h := near n
  unfold slack steps
  unfold probeTime at *
  omega

lemma adjusted_close {ε : ℝ} (p : 0 < probeTime n)
    (e : Accuracy (Stress.rect P) z d ε (Set.Icc (probeTime n:ℝ) (20*probeTime n)))
    (k : ℕ) (a : 9*probeTime n ≤ k) (b : k ≤ steps n) :
    |adjusted (box n) P z k - d| ≤ ε := by
  have x := spatial n p
  have g : 9*(probeTime n:ℝ) ≤ k := by exact_mod_cast a
  have t : (k:ℝ) ≤ 180 * probeTime n := by exact_mod_cast b.trans (endpoints p).2.2
  exact e ((k:ℝ)*(1/9)) ⟨by linarith,by linarith⟩ _ x _ x

theorem estimate {ε : ℝ} (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (p : 0 < probeTime n) (r : 0 < d) (q : ε ≤ d/2)
    (e : Accuracy (Stress.rect P) z d ε (Set.Icc (probeTime n:ℝ) (20*probeTime n))) :
    curve (row (diag i) Y n) (probeTime n) ≤ 32*d*ε*|early Y n (probeTime n)| := by
  obtain ⟨u,v,_⟩ := endpoints p
  have c := adjusted_close p e
  have h := normalized_comparison f a (near n).1 p z
  have t : 0 < (d:ℝ) := Nat.cast_pos.mpr r
  exact normalized_estimate t q (c _ (by omega) le_rfl) (c _ (by omega) v)
    (spread_small t q (c _ le_rfl (by omega)) (c _ (by omega) (by omega))
      (c _ (by omega) (by omega))) h

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectLate -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Real

def EarlyBound (Y : Samples 2 → ℂ) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, |early Y n (probeTime n)| ≤ C

lemma speed (u : 0 < μ) (C : ℝ) :
    Tendsto (fun n => C*exp (-μ * probeTime n)) atTop (𝓝 0) := by
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-μ)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos u))).comp grows
  have q := v.const_mul C
  rw [mul_zero] at q
  exact q.congr fun n => by simp only [Function.comp_apply,← Real.exp_nat_mul,mul_comm (-μ)]

theorem late_test (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : Fast (Stress.rect P) z d (pref d) μ) (r : 0 < d)
    (u : 0 < μ) (e : EarlyBound Y) : ConnectedPair.Probe (diag i) Y μ probeTime := by
  obtain ⟨K,k⟩ := e
  have t : Tendsto (fun n => (probeTime n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grows
  have y : 0 < (d:ℝ)/2 := _root_.half_pos (Nat.cast_pos.mpr r)
  refine ⟨grows,32*d*pref d*K,?_⟩
  filter_upwards [t.eventually (h 20),grows.eventually (eventually_gt_atTop 0),
    (speed u (pref d)).eventually (gt_mem_nhds y),k] with n b p c v
  refine ⟨(near n).1,(estimate f a p r (le_of_lt c) b).trans ?_⟩
  have w := LimitRank.pref_pos d
  refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, mul_comm (probeTime n : ℝ) (-μ)]
  exact le_of_eq (by ac_rfl)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectScale -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

lemma resize (g : 0 < L) (p : Fast (Five.box P L) z d C μ) :
    Fast (Stress.rect P) (z/L^3) d C (μ/L) := by
  intro K
  have h : Tendsto (fun a : ℝ => a/L) atTop atTop :=
    tendsto_id.atTop_div_const g
  filter_upwards [h.eventually (p K)] with a u
  intro t ht x hx y hy
  have scale (w : ℝ) (r : w ∈ Set.Icc a (K*a)) : w/L ∈ Set.Icc (a/L) (K*(a/L)) := by
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right r.1 g.le,div_le_div_of_nonneg_right r.2 g.le⟩
  have v := u _ (scale t ht) _ (scale x hx) _ (scale y hy)
  change LimitRank.CloseAt _ _ _ (C * Real.exp (-μ * (a/L))) _ _ _ at v
  simp only [LimitRank.CloseAt,LimitRank.Z,LimitRank.excess,Five.box,
    div_mul_cancel₀ _ g.ne'] at v
  rw [show z*(t/L*(x/L)*(y/L)) = z/L^3*(t*x*y) by ring,
    show -μ*(a/L) = -(μ/L)*a by ring] at v
  exact v

def Scalar (l r : ℕ) : Prop :=
  ∃ P z d μ, Replicas.Profile l P ∧ 0 < d ∧ d ≤ r ∧ 0 < μ ∧
    Fast (Stress.rect P) z d (pref d) μ

theorem scalar_of_rank (f : Candidate 1 l P) (g : 0 < L)
    (u : Result (Five.box (relative P 1) L) r) : Scalar l r := by
  obtain ⟨z,d,μ,b,c,j,_,h,_⟩ := u
  exact ⟨_,_,d,_,(Stress.relative_data f).2,b,c,div_pos j g,resize g h⟩

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectRank -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

theorem general_test (f : Candidate 1 l P) (g : 0 < L)
    (u : 0 < r) (p : Five.Small (Five.box P L) r) (a : 0 < W)
    (e : ready r W (3440*Five.delta (Five.box P L))) : Scalar l r :=
  scalar_of_rank f g (LimitRank.five_result one_pos f g u p a e _)

theorem sharp_test (f : Candidate 1 l P) (g : 0 < L)
    (u : Five.delta (Five.box P L) ≤ 1/51200)
    (p : Real.exp (Five.logB (Five.box P L)) ≤ 5/4) : Scalar l 1 :=
  scalar_of_rank f g (LimitRank.sharp_result one_pos f g u p _)

theorem common_probe (h : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → EarlyBound Y → ConnectedPair.Probe (diag i) Y μ probeTime := by
  obtain ⟨P,z,d,μ,f,v,_,w,p⟩ := h
  exact ⟨μ,w,fun _ _ a e => late_test f a p v w e⟩

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectExclude -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

/-- The ordered sum over pairs of distinct transfer eigenvectors. -/
def defect (f : ℕ → ℝ) (m : ℕ) := f m ^ 2 - f (m+m)

def skip {α : Type} [DecidableEq α] (v : α → α → ℝ) (i j : α) :=
  if i = j then 0 else v i j

lemma sum_skip {α : Type} [Fintype α] [DecidableEq α] (v : α → α → ℝ) :
    ∑ i, ∑ j, skip v i j = (∑ i, ∑ j, v i j) - ∑ i, v i i := by
  have e (i j) : skip v i j = v i j - if i = j then v i i else 0 := by
    by_cases t : i = j <;> simp [skip,t]
  simp [e,Finset.sum_sub_distrib]

lemma sum_defect (m : ℕ) :
    ∑ i, ∑ j, skip (fun i j => R.E i^m * R.E j^m) i j = defect R.sums m := by
  simp only [sum_skip,defect,Slab.FiniteRow.sums,pow_add,← Finset.mul_sum,← Finset.sum_mul,sq]

lemma defect_pos (m : ℕ) : 0 ≤ defect R.sums m := by
  rw [← sum_defect]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  unfold skip
  split
  · exact le_rfl
  exact mul_nonneg (pow_nonneg (R.pos _) _) (pow_nonneg (R.pos _) _)

lemma exclude (m : ℕ) {i j : Fin R.size} (h : i ≠ j) :
    R.E i^m * R.E j^m ≤ defect R.sums m := by
  let v := skip fun i j => R.E i^m * R.E j^m
  have q (x y) : 0 ≤ v x y := by
    unfold v skip
    split
    · exact le_rfl
    exact mul_nonneg (pow_nonneg (R.pos _) _) (pow_nonneg (R.pos _) _)
  rw [← sum_defect]
  have e : R.E i^m * R.E j^m = v i j := by simp [v,skip,h]
  exact e.le.trans ((single_le_sum (f:=v i) (fun _ _ => q _ _) (mem_univ j)).trans
    (single_le_sum (f:=fun i => ∑ j, v i j) (fun i _ => sum_nonneg fun j _ => q _ _) (mem_univ i)))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectSplit -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

def term (a b : ℕ) (s : ℝ) (i j : Fin R.size) :=
  R.E i ^ (a+2) * R.E j ^ (b+2) * ‖element R s i j‖^2

def part (a b : ℕ) (s : ℝ) := ∑ i, term R a b s i i

def rest (a b : ℕ) (s : ℝ) := ∑ i, ∑ j, skip (term R a b s) i j

lemma term_pos (a b : ℕ) (s : ℝ) (i j : Fin R.size) : 0 ≤ term R a b s i j :=
  mul_nonneg (mul_nonneg (pow_nonneg (R.pos _) _) (pow_nonneg (R.pos _) _)) (sq_nonneg _)

lemma rest_pos (a b : ℕ) (s : ℝ) : 0 ≤ rest R a b s := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  unfold skip
  split
  · exact le_rfl
  exact term_pos _ _ _ _ _ _

lemma split_pair (a b : ℕ) (s : ℝ) : raw R a b s = rest R a b s + part R a b s := by
  rw [rest,sum_skip,part,sub_add_cancel]
  rfl

theorem bound_rest (a b m : ℕ) (s t : ℝ) :
    rest R (a+m) (b+m) s ≤ defect R.sums m * rest R a b t := by
  simp only [rest,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · simp [skip,e]
  simp only [skip,if_neg e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exclude R m e) (term_pos _ _ _ _ _ _))
  simp only [term,different R e,pow_add]
  exact le_of_eq (by ring)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectMean -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

def entry (s : ℝ) (i : Fin R.size) := (element R s i i).re

lemma entry_norm (s : ℝ) (i : Fin R.size) : ‖element R s i i‖ ^ 2 = entry R s i ^ 2 := by
  have e : (entry R s i:ℂ) = element R s i i :=
    Complex.conj_eq_iff_re.mp (transpose R s i i).symm
  conv_lhs => rw [← e,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma shifted_entry (s : ℝ) (i : Fin R.size) :
    entry R s i = s * R.E i + (R.M i i).re := by
  simp [entry,element,Slab.FiniteRow.T]

def mean (n : ℕ) (s : ℝ) := ∑ i, R.E i ^ (n+1) * entry R s i

def energy (n : ℕ) (s : ℝ) := ∑ i, R.E i ^ n * entry R s i ^ 2

lemma energy_part (a b : ℕ) (s : ℝ) : energy R (a+b+4) s = part R a b s := by
  unfold energy part
  refine sum_congr rfl fun i _ => ?_
  rw [term,entry_norm,← pow_add,show a+2+(b+2) = a+b+4 by omega]

lemma single_mean (n : ℕ) (s : ℝ) :
    traceRead R.T R.M (ThermalRigidity.single n) s = mean R (n+1) s := by
  rw [traceRead,Slab.head]
  simp only [show Slab.word (fun i : Fin 0 =>
      slab R.T R.M s (ThermalRigidity.single n i.succ)) = 1 by simp [Slab.word], Matrix.mul_one]
  simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,ThermalRigidity.single,
    Slab.slab_entry,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mean,entry,element]

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectVariance -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

def oscillation (n : ℕ) (s : ℝ) (i j : Fin R.size) :=
  R.E i ^ n * R.E j ^ n * (R.E j * entry R s i - R.E i * entry R s j)^2

lemma independent (n : ℕ) (s t : ℝ) (i j : Fin R.size) :
    oscillation R n s i j = oscillation R n t i j := by
  simp only [oscillation,shifted_entry]
  ring

lemma expand (x y u v : ℝ) (n : ℕ) :
    x^n*y^n*(y*u - x*v)^2 =
      x^n*u^2*y^(n+2) + x^(n+2)*(y^n*v^2) - 2*(x^(n+1)*u*(y^(n+1)*v)) := by
  simp only [pow_add];ring

theorem variance (n : ℕ) (s : ℝ) :
    ∑ i, ∑ j, oscillation R n s i j =
    2 * (R.sums (n+2)*energy R n s - mean R n s ^ 2) := by
  simp only [oscillation,expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Slab.FiniteRow.sums,mean,energy]
  ring


lemma below_trace (n : ℕ) (i : Fin R.size) : R.E i^n ≤ R.sums n :=
  single_le_sum (f:=fun i => R.E i^n) (fun j _ => pow_nonneg (R.pos j) n) (mem_univ i)

lemma mixed_trace (a b : ℕ) (i j : Fin R.size) :
    R.E i^a * R.E j^b ≤ R.sums (a+b) := by
  rcases le_total (R.E i) (R.E j) with k|k
  · refine le_trans ?_ (below_trace R _ j)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (R.pos i) k _) (pow_nonneg (R.pos _) _)
  refine le_trans ?_ (below_trace R _ i)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R.pos j) k _) (pow_nonneg (R.pos _) _)

lemma below_energy (n : ℕ) (s : ℝ) (i : Fin R.size) :
    R.E i^n * entry R s i ^ 2 ≤ energy R n s :=
  single_le_sum (f:=fun j => R.E j^n * entry R s j ^ 2)
    (fun j _ => mul_nonneg (pow_nonneg (R.pos j) n) (sq_nonneg _)) (mem_univ i)

lemma energy_pos (n : ℕ) (s : ℝ) : 0 ≤ energy R n s :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg (R.pos i) _) (sq_nonneg _)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectWeights -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

lemma one_weight (n m : ℕ) (t : ℝ) (i j : Fin R.size) :
    R.E i ^ (n+2*m) * R.E j ^ (n+2*m) * (R.E j * entry R t i)^2 ≤
      R.E i^m * R.E j^m * (R.sums (n+2*m+2) * energy R n t) := by
  have u := mixed_trace R m (n+m+2) i j
  have x := R.pos i
  have y := R.pos j
  rw [show m+(n+m+2) = n+2*m+2 by omega] at u
  have h : 0 ≤ R.sums (n+2*m+2) := le_trans (by positivity) u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul u (below_energy R n t i) (by positivity) h) (by positivity))
  simp only [two_mul,pow_add]
  exact le_of_eq (by ring)

lemma oscillation_bound (n m : ℕ) (s t : ℝ) (i j : Fin R.size) :
    oscillation R (n+2*m) s i j ≤
      skip (fun x y => R.E x^m * R.E y^m) i j *
        (4 * (R.sums (n+2*m+2) * energy R n t)) := by
  rw [independent R _ s t]
  by_cases h : i = j
  · subst j; simp [oscillation,skip]
  have a := one_weight R n m t i j
  have b := one_weight R n m t j i
  rw [mul_comm (R.E j ^ (n+2*m)),mul_comm (R.E j ^ m)] at b
  have x := R.pos i
  have y := R.pos j
  have v : (R.E j * entry R t i - R.E i * entry R t j)^2 ≤
      2*((R.E j * entry R t i)^2 + (R.E i * entry R t j)^2) := by
    nlinarith [sq_nonneg (R.E j * entry R t i + R.E i * entry R t j)]
  simp only [oscillation,skip,if_neg h]
  refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
  linarith only [a,b]

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectEnergy -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

theorem energy_bound (n m : ℕ) (s t : ℝ) :
    R.sums (n+2*m+2) * energy R (n+2*m) s - mean R (n+2*m) s ^ 2 ≤
      2 * defect R.sums m * (R.sums (n+2*m+2) * energy R n t) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    oscillation_bound R n m s t i j
  simp only [variance,← Finset.sum_mul,sum_defect] at h
  linarith only [h]

lemma combine {D S A B C X Y : ℝ} (u : 0 ≤ S) (v : 0 ≤ D) (b : 0 ≤ B)
    (p : A ≤ D * B) (q : S*X - C ≤ 2*D*(S*Y)) :
    S*(A+X) - C ≤ 2*D*(S*(B+Y)) := by
  linarith only [q,mul_le_mul_of_nonneg_left p u,mul_nonneg v (mul_nonneg u b)]

theorem raw_center (a b m : ℕ) (s t : ℝ) :
    R.sums (a+b+6+2*m) * raw R (a+m) (b+m) s - mean R (a+b+4+2*m) s ^ 2 ≤
    2 * defect R.sums m * (R.sums (a+b+6+2*m) * raw R a b t) := by
  rw [split_pair,split_pair]
  apply combine (sum_nonneg fun i _ => pow_nonneg (R.pos i) _) (defect_pos R m)
    (rest_pos R _ _ _) (bound_rest R a b m s t)
  have h := energy_bound R (a+b+4) m s t
  rw [energy_part,show a+b+4+2*m+2 = a+b+6+2*m by omega,
    show a+b+4+2*m = a+m+(b+m)+4 by omega,energy_part] at h
  rw [show a+b+4+2*m = a+m+(b+m)+4 by omega]
  exact h

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectClose -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

def centerCost (Y : Slab.Data) (a b m : ℕ) (s : ℝ) :=
  Y.1 (a+b+5+2*m) * read Y (a+m) (b+m) s -
  (Y.2 0 (ThermalRigidity.single (a+b+3+2*m)) s)^2

def price (Y : Slab.Data) (a b m : ℕ) (t : ℝ) :=
  2 * (Y.1 m ^ 2 - Y.1 (m+m+1)) * (Y.1 (a+b+5+2*(m+1)) * read Y a b t)

theorem center_closed (a b m : ℕ) (s t : ℝ) {c : ℝ} {Y : Slab.Data}
    (h : Y ∈ Slab.admissible c) :
    centerCost Y a b (m+1) s ≤ price Y a b m t := by
  let S : Set Slab.Data := {D | centerCost D a b (m+1) s ≤ price D a b m t}
  have z : IsClosed S := by
    apply isClosed_le
    · unfold centerCost read;fun_prop
    unfold price read;fun_prop
  suffices k : Slab.models c ⊆ S from closure_minimal k z h
  rintro D ⟨⟨A,_⟩,rfl⟩
  simp only [S,Set.mem_setOf_eq,centerCost,price,Slab.rowData,Slab.sample,read,
    compute_trace,single_mean]
  rw [show a+b+5+2*(m+1)+1 = a+b+6+2*(m+1) by omega,
    show a+b+3+2*(m+1)+1 = a+b+4+2*(m+1) by omega,
    show m+m+1+1 = m+1+(m+1) by omega]
  exact raw_center A a b (m+1) s t

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectCenter -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

lemma mean_zero (l : ℕ) (i : Axis) (w : Mesh 1) (a : ℕ) :
    (patch B l i w).data.2 0 (ThermalRigidity.single a) (shift B l i (a+3) w) = 0 := by
  rw [Orbit.read_eq,← ThermalRigidity.single_time 3 a,shift,dif_pos (positive_period _)]
  have y := positive_period (ThermalRigidity.single a)
  have z := centered_eq l i (probe B y (Orbit.gaps (ThermalRigidity.single a)) w)
  rw [local_one] at z
  exact mul_eq_zero_of_right _ (congrArg Complex.re z)

theorem station_center (l : ℕ) (i : Axis) (w : Mesh 1) (a b : ℕ)
    (h : 0 < m) (t : ℝ) :
    read (patch B l i w).data (a+m) (b+m) (shift B l i (a+b+6+2*m) w) ≤
    2 * defect (patch B l i w).sumZ m * read (patch B l i w).data a b t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let u := a+b+6+2*(r+1)
  have p : 0 < (patch B l i w).sumZ u := by
    rw [scaled_sum B l i w (show 0 < u by unfold u;omega)];exact Real.exp_pos _
  have y := mean_zero B l i w (a+b+3+2*(r+1))
  rw [show a+b+3+2*(r+1)+3 = u by unfold u;omega] at y
  have v := center_closed a b r (shift B l i u w) t
    ((patch B l i w).exact_model (patch_valid B l i w) (lt_add_one _))
  rw [centerCost,price,y,zero_pow (by decide : 2 ≠ 0),sub_zero] at v
  have e (j) : (patch B l i w).data.1 j = (patch B l i w).sumZ (j+1) := rfl
  simp only [e,show a+b+5+2*(r+1)+1 = u by unfold u;omega,
    show r+r+1+1 = r+1+(r+1) by omega] at v
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm]
  exact v

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectDecay -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

theorem centered_pair (f : Replicas.Profile l P) (h : RealizesPair l (diag i) Y)
    (a b : ℕ) (p : 0 < m) :
    sums B P (a+b+6+2*m) * (Y (locations B (a+m) (b+m))).re ≤
      2 * defect (sums B P) m * (sums B P (a+b+6) * (Y (locations B a b)).re) := by
  let G := LengthChange.base LengthChange.unitBox ⊓ comap Mesh.a (𝓝[>] (0:ℝ))
  have u : LengthChange.unitBox ∈ sizes := fun _ => one_pos
  haveI : G.NeBot := LengthChange.realizable u le_rfl
  have z : Tendsto Mesh.a G (𝓝 0) := (show Tendsto thermalNode
    (LengthChange.base LengthChange.unitBox) (𝓝 (0,LengthChange.unitBox))
    from tendsto_comap).fst_nhds.mono_left inf_le_left
  have y := pair_limit B (a:=a+m) (b:=b+m) z f h
    (show a+m+(b+m)+6 = a+b+6+2*m by omega)
  have d := (((trace_limit B (j:=i) f z p).pow 2).sub
    (trace_limit B (j:=i) f z (show 0 < m+m by omega))).const_mul 2
  have x := d.mul (pair_limit B (a:=a) (b:=b) z f h rfl)
  exact le_of_tendsto_of_tendsto y x (Eventually.of_forall fun w =>
    station_center B l i w a b p (shift B l i (a+b+6) w))

lemma defect_adjust (f : ℕ → ℝ) (r : ℝ) (m : ℕ) :
    defect (adjust f r) m = r^(2*m) * defect f m := by
  simp only [defect,adjust,two_mul,pow_add]
  ring

lemma normalized_decay {f : ℕ → ℝ} {r : ℝ} (h : 0 < r)
    (e : b+2*m = a) (g : f a * x ≤ 2 * defect f m * (f b * y)) :
    adjust f r a * x ≤ 2 * defect (adjust f r) m * (adjust f r b * y) := by
  rw [defect_adjust,adjust,adjust,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left g (pow_nonneg h.le _))
  rw [← e,pow_add]
  exact le_of_eq (by ring)

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectMiddle -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

theorem middle_normal (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : m ≤ n) (z : ℝ) :
    adjusted (box n) P z (steps n) * row (diag i) Y n (m+1) ≤
    2 * defect (adjusted (box n) P z) (9*m+9) *
      (adjusted (box n) P z (slack n m + 6) * early Y n m) := by
  have d := fits h
  have e : slack n m + 6 + 2*(9*m+9) = steps n := by omega
  have t := centered_pair (box n) f a (slack n m) 0 (by omega : 0 < 9*m+9)
  rw [Nat.add_zero,e,cube_value (i:=i) (n:=n) (j:=m+1) (by omega) (by omega)] at t
  rw [change_bulk]
  exact normalized_decay (Real.exp_pos _) e t

lemma defect_small {ε : ℝ} {f : ℕ → ℝ} (q : ε ≤ 1/2)
    (u : |f m-1| ≤ ε) (v : |f (m+m)-1| ≤ ε) :
    |2 * defect f m| ≤ 8*1*ε := by
  have h := box_range one_pos q u u
  rw [abs_le] at u v
  rw [defect,abs_le]
  constructor <;> nlinarith

theorem middle_estimate {ε : ℝ} (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (p : 0 < probeTime n) (q : ε ≤ 1/2)
    (e : Accuracy (Stress.rect P) z 1 ε (Set.Icc (probeTime n:ℝ) (20*probeTime n))) :
    row (diag i) Y n (probeTime n+1) ≤ 32*1*ε*|early Y n (probeTime n)| := by
  obtain ⟨u,v,_⟩ := endpoints p
  have c := adjusted_close p e
  simp only [Nat.cast_one] at c
  have h := middle_normal f a (near n).1 z
  have w := fits (near n).1
  exact normalized_estimate one_pos q (c _ (by omega) le_rfl) (c _ (by omega) v)
    (defect_small q (c _ (by omega) (by omega)) (c _ (by omega) (by omega))) h

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectAbsolute -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

lemma upper (a : RealizesPair l (diag i) Y) (p : m ≤ n) :
    row (diag i) Y n m ≤ curve (row (diag i) Y n) m +
      2 * row (diag i) Y n (m+1) := by
  have h : 0 ≤ row (diag i) Y n (m+2) :=
    (a.positive (room (by omega : m+2 ≤ n+2))).1
  rw [curve]
  linarith

def Tail (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ K : ℝ, ∀ᶠ n in atTop, row p Y n (probeTime n) ≤ K * exp (-μ)^(probeTime n)

theorem tail_estimate (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : Fast (Stress.rect P) z 1 (pref 1) μ) (u : 0 < μ) (e : EarlyBound Y) :
    Tail (diag i) Y μ := by
  obtain ⟨K,k⟩ := e
  have t : Tendsto (fun n => (probeTime n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grows
  have y : 0 < (1:ℝ)/2 := by norm_num
  refine ⟨96*pref 1*K,?_⟩
  filter_upwards [t.eventually (h 20),grows.eventually (eventually_gt_atTop 0),
    (speed u (pref 1)).eventually (gt_mem_nhds y),k] with n b p c v
  have q := le_of_lt c
  have w := LimitRank.pref_pos 1
  have y := middle_estimate f a p q b
  have r := estimate f a p one_pos (by simpa only [Nat.cast_one] using q) b
  simp only [Nat.cast_one] at r
  refine (upper a (near n).1).trans ?_
  rw [← Real.exp_nat_mul,mul_comm (probeTime n:ℝ)]
  change |early Y n (probeTime n)| ≤ K at v
  linarith only [y,r,mul_le_mul_of_nonneg_left v
    (show 0 ≤ pref 1*exp (-μ*probeTime n) by positivity)]

theorem Tail.zero {p : Label} (h : Tail p Y μ) (u : 0 < μ) (a : RealizesPair l p Y) :
    Tendsto (fun n => row p Y n (probeTime n)) atTop (𝓝 0) := by
  obtain ⟨K,k⟩ := h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (a.positive (room ((near n).1.trans (Nat.le_add_right _ 2)))).1) ?_ (speed u K)
  filter_upwards [k] with n v
  rwa [← Real.exp_nat_mul,mul_comm (probeTime n:ℝ)] at v

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectIncrease -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

lemma mass_pos (m : ℕ) : 0 ≤ R.sums m := sum_nonneg fun i _ => pow_nonneg (R.pos i) _

lemma stretch (a b m : ℕ) (t : ℝ) :
    raw R (a+m) b t ≤ R.sums m * raw R a b t := by
  simp only [raw,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (below_trace R m i) (term_pos R a b t i j))
  simp only [pow_add]
  exact le_of_eq (by ring)

lemma invariant_rest (a b : ℕ) (s t : ℝ) :
    rest R a b s = rest R a b t := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [skip,e]
  simp only [skip,if_neg e,term,different R e]

lemma invariant_raw (a b : ℕ) (s t : ℝ) :
    R.sums (a+b+6) * raw R a b s - mean R (a+b+4) s ^ 2 =
    R.sums (a+b+6) * raw R a b t - mean R (a+b+4) t ^ 2 := by
  have h : ∑ i, ∑ j, oscillation R (a+b+4) s i j =
      ∑ i, ∑ j, oscillation R (a+b+4) t i j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => independent R _ _ _ i j
  rw [variance,variance,energy_part,energy_part] at h
  rw [split_pair,split_pair,invariant_rest R a b s t]
  linarith only [h]

theorem raw_initial (a b m : ℕ) (s t : ℝ) :
    R.sums (a+m+b+6) * raw R (a+m) b s - mean R (a+m+b+4) s ^ 2 ≤
    R.sums (a+m+b+6) * (R.sums m * raw R a b t) := by
  rw [invariant_raw R _ _ s t]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (stretch R a b m t) (mass_pos R _))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectInitial -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

def startCost (Y : Slab.Data) (a b m : ℕ) (s : ℝ) :=
  Y.1 (a+m+b+5) * read Y (a+m) b s -
  (Y.2 0 (ThermalRigidity.single (a+m+b+3)) s)^2

theorem start_closed (a b m : ℕ) (s t : ℝ) {c : ℝ} {Y : Slab.Data}
    (h : Y ∈ Slab.admissible c) :
    startCost Y a b (m+1) s ≤ Y.1 (a+(m+1)+b+5)*(Y.1 m * read Y a b t) := by
  let S : Set Slab.Data := {D | startCost D a b (m+1) s ≤ D.1 (a+(m+1)+b+5)*(D.1 m * read D a b t)}
  have z : IsClosed S := by
    apply isClosed_le
    · unfold startCost read;fun_prop
    unfold read;fun_prop
  suffices k : Slab.models c ⊆ S from closure_minimal k z h
  rintro D ⟨⟨A,_⟩,rfl⟩
  simp only [S,Set.mem_setOf_eq,startCost,Slab.rowData,Slab.sample,read,
    compute_trace,single_mean]
  exact raw_initial A a b (m+1) s t

theorem station_initial (l : ℕ) (i : Axis) (w : Mesh 1) (a b : ℕ)
    (h : 0 < m) (t : ℝ) :
    read (patch B l i w).data (a+m) b (shift B l i (a+m+b+6) w) ≤
    (patch B l i w).sumZ m * read (patch B l i w).data a b t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let u := a+(r+1)+b+6
  have p : 0 < (patch B l i w).sumZ u := by
    rw [scaled_sum B l i w (show 0 < u by unfold u;omega)];exact Real.exp_pos _
  have y := mean_zero B l i w (a+(r+1)+b+3)
  have v := start_closed a b r (shift B l i u w) t
    ((patch B l i w).exact_model (patch_valid B l i w) (lt_add_one _))
  change (patch B l i w).data.2 0 _ (shift B l i u w) = 0 at y
  rw [startCost,y,zero_pow (by decide : 2 ≠ 0),sub_zero] at v
  exact le_of_mul_le_mul_left v p

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectStart -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

theorem start_pair (f : Replicas.Profile l P) (h : RealizesPair l (diag i) Y)
    (a b : ℕ) (p : 0 < m) :
    sums B P (a+m+b+6) * (Y (locations B (a+m) b)).re ≤
      sums B P m * (sums B P (a+b+6) * (Y (locations B a b)).re) := by
  let G := LengthChange.base LengthChange.unitBox ⊓ comap Mesh.a (𝓝[>] (0:ℝ))
  have u : LengthChange.unitBox ∈ sizes := fun _ => one_pos
  haveI : G.NeBot := LengthChange.realizable u le_rfl
  have z : Tendsto Mesh.a G (𝓝 0) := (show Tendsto thermalNode
    (LengthChange.base LengthChange.unitBox) (𝓝 (0,LengthChange.unitBox))
    from tendsto_comap).fst_nhds.mono_left inf_le_left
  have y := pair_limit B (a:=a+m) (b:=b) z f h rfl
  have x := (trace_limit B (j:=i) f z p).mul (pair_limit B (a:=a) (b:=b) z f h rfl)
  exact le_of_tendsto_of_tendsto y x (Eventually.of_forall fun w =>
    station_initial B l i w a b p (shift B l i (a+b+6) w))

lemma adjust_start {f : ℕ → ℝ} {r : ℝ} (h : 0 < r)
    (e : b+m = a) (g : f a * x ≤ f m * (f b * y)) :
    adjust f r a * x ≤ adjust f r m * (adjust f r b * y) := by
  unfold adjust
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left g (pow_nonneg h.le _))
  rw [← e,pow_add]
  exact le_of_eq (by ring)

theorem start_normal (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : m ≤ n) (z : ℝ) :
    adjusted (box n) P z (steps n) * row (diag i) Y n 0 ≤
    adjusted (box n) P z (18*m+18) * (adjusted (box n) P z (slack n m + 6) * early Y n m) := by
  have d := fits h
  have t := start_pair (box n) f a (slack n m) 0 (by omega : 0 < 18*m+18)
  rw [cube_value (i:=i) (n:=n) (j:=0) (by omega) rfl,
    show slack n m + (18*m+18)+0+6 = steps n by omega, Nat.add_zero] at t
  rw [change_bulk]
  exact adjust_start (Real.exp_pos _) (by omega) t

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectBudget -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

lemma start_bound (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (p : 0 < probeTime n) (r : 0 < d)
    (e : Accuracy (Stress.rect P) z d (1/2) (Set.Icc (probeTime n:ℝ) (20*probeTime n))) :
    row (diag i) Y n 0 ≤ 32*d*(1/2)*|early Y n (probeTime n)| := by
  obtain ⟨u,v,_⟩ := endpoints p
  have c := adjusted_close p e
  have h := start_normal f a (near n).1 z
  have t : (1:ℝ) ≤ d := by exact_mod_cast r
  have y := fits (near n).1
  have w := c (18*probeTime n+18) (by omega) (by omega)
  rw [abs_le] at w
  exact normalized_estimate (Nat.cast_pos.mpr r) (by linarith)
    (c _ (by omega) le_rfl) (c _ (by omega) v) (abs_le.mpr ⟨by linarith,by linarith⟩) h

theorem initial (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : Fast (Stress.rect P) z d (pref d) μ) (r : 0 < d)
    (u : 0 < μ) (e : EarlyBound Y) : InitialBound (diag i) Y := by
  obtain ⟨K,k⟩ := e
  have t : Tendsto (fun n => (probeTime n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grows
  have y : 0 < (1:ℝ)/2 := by norm_num
  refine ⟨32*d*(1/2)*K,?_⟩
  filter_upwards [t.eventually (h 20),grows.eventually (eventually_gt_atTop 0),
    (speed u (pref d)).eventually (gt_mem_nhds y),k] with n b p c v
  have w := start_bound f a p r (z:=z)
    (fun _ i _ j _ l => (b _ i _ j _ l).trans c.le)
  rw [row,Nat.cast_zero] at w
  exact w.trans (mul_le_mul_of_nonneg_left v (by positivity))

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectWindow -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

lemma initial_budget (a : RealizesPair l p Y) (b : InitialBound p Y) :
    EliminateDrift.Budget p Y := by
  obtain ⟨H,h⟩ := b
  refine ⟨H,h.mono fun n y => ?_⟩
  refine (ConnectedPair.reading_le a (Nat.zero_le _) (by omega)).trans ?_
  simpa only [row,Nat.cast_zero] using y

def arrow (p : Label) (Y : Samples 2 → ℂ) (M : ℕ → ℕ) (n : ℕ) :=
  (M n:ℝ) * OffsetYM.loss p Y n (M n)

/-- A single bound uniform up to a moving terminal time. -/
def Window (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) (M : ℕ → ℕ) (C : ℝ) :=
  Tendsto M atTop atTop ∧ Tendsto (arrow p Y M) atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, ∀ j : ℕ, j+1 ≤ M n →
    row p Y n (M n) ≤ row p Y n (j+1) ∧
    row p Y n (j+1) ≤ row p Y n (M n) + (C*exp (-μ)^j + arrow p Y M n)

theorem window (a : RealizesPair l p Y) (b : InitialBound p Y)
    (u : 0 < μ) (e : ConnectedPair.Probe p Y μ M) : ∃ C, Window p Y μ M C := by
  have g := initial_budget a b
  have v := ConnectedPair.late_slope a u e (ConnectedPair.late_bound a e g)
  obtain ⟨H,h⟩ := EliminateDrift.first_bound a g
  obtain ⟨r,K,k⟩ := e
  refine ⟨ConnectedPair.amp (exp (-μ)) H K,r,v,?_⟩
  filter_upwards [h,k] with n y t
  intro j f
  refine ⟨ConnectedPair.reading_le a f (by omega),?_⟩
  have d := ConnectedPair.bound_at a t.1 t.2 y (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr u)) f
  have q := mul_nonneg (Nat.cast_nonneg (j+1) : (0:ℝ) ≤ _) (OffsetYM.positive a t.1)
  unfold ConnectedPair.residual ConnectedPair.sample at d
  unfold arrow row
  unfold row at d
  linarith only [d,q]

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectVacuum -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

def atom (ν : FiniteMeasure Heat) := (spectral ν : Measure ℝ).real {0}

lemma law_values (e : PlaneLimit atTop w p Y ν) (j : ℕ) :
    Tendsto (fun n => row p Y (w n) (j+1)) atTop (𝓝 (Five.Exterior.Strip.physical ν (j+1))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (e ((j:ℝ)+1) (by positivity) _ tendsto_const_nhds)
  simp only [Function.comp_def,Complex.ofReal_re] at h
  simpa only [row,Nat.cast_add,Nat.cast_one] using h

lemma atom_limit (ν : FiniteMeasure Heat) :
    Tendsto (fun j : ℕ => Five.Exterior.Strip.physical ν (j+1)) atTop (𝓝 (atom ν)) :=
  (spectral_laplace ν).vacuum.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (g:=fun n => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop)

lemma Window.at_fixed (e : Window p Y μ M C) (h : Tendsto w atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, row p Y (w n) (M (w n)) ≤ row p Y (w n) (j+1) ∧
      row p Y (w n) (j+1) ≤ row p Y (w n) (M (w n)) +
        (C*exp (-μ)^j + arrow p Y M (w n)) := by
  filter_upwards [h.eventually e.2.2,(e.1.comp h).eventually
    (eventually_ge_atTop (j+1))] with n z y
  exact z j y

theorem late_vacuum (u : 0 < μ) (e : Window p Y μ M C)
    (h : Tendsto w atTop atTop) (g : PlaneLimit atTop w p Y ν) :
    Tendsto (fun n => row p Y (w n) (M (w n))) atTop (𝓝 (atom ν)) := by
  have l := (atom_limit ν).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr u))).const_mul C)
  rw [mul_zero,sub_zero] at l
  apply tendsto_order.mpr
  constructor
  · intro x v
    obtain ⟨j,t⟩ := (l.eventually (lt_mem_nhds v)).exists
    have z := (law_values g j).sub ((e.2.1.comp h).const_add (C*exp (-μ)^j))
    rw [add_zero] at z
    filter_upwards [z.eventually (lt_mem_nhds t),e.at_fixed h j] with n a b
    exact lt_of_lt_of_le a (sub_le_iff_le_add.mpr b.2)
  intro x v
  obtain ⟨j,t⟩ := ((atom_limit ν).eventually (gt_mem_nhds v)).exists
  filter_upwards [(law_values g j).eventually (gt_mem_nhds t),e.at_fixed h j] with n a b
  exact lt_of_le_of_lt b.1 a

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectLaw -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

def GapLaw (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) (w : ℕ → ℕ) (ν : FiniteMeasure Heat) :=
  Tendsto (fun n => row p Y (w n) (probeTime (w n))) atTop (𝓝 (atom ν)) ∧
  (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
  Cutoff.Words.Reconstruct.Gap (TimeSector.model ν) μ

theorem law_gap (u : 0 < μ) (e : Window p Y μ probeTime C)
    (h : Tendsto w atTop atTop) (g : PlaneLimit atTop w p Y ν) : GapLaw p Y μ w ν := by
  have r := late_vacuum u e h g
  have q (j : ℕ) : Five.Exterior.Strip.physical ν (j+1) - atom ν ≤ exp (-(j:ℝ)*μ)*C := by
    have z := r.add ((e.2.1.comp h).const_add (C*exp (-μ)^j))
    rw [add_zero] at z
    have a := le_of_tendsto_of_tendsto (law_values g j) z ((e.at_fixed h j).mono fun _ t => t.2)
    rw [neg_mul,← mul_neg,exp_nat_mul,mul_comm]
    linarith only [a]
  have b : (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 :=
    Midpoint.open_end fun _ _ t => measure_mono_null Set.Ioo_subset_Ioc_self
      (Cutoff.Mixed.no_slice_const (spectral_laplace ν) q t)
  exact ⟨r,b,TimeSector.scalar_gap.mpr b⟩

lemma atom_null {ν : FiniteMeasure Heat} (u : atom ν = 0) :
    (spectral ν : Measure ℝ) {0} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top _ _)).mp u

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectConclusions -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

def Conclusions (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) :=
  InitialBound p Y ∧ ConnectedPair.Probe p Y μ probeTime ∧
  (∃ C, Window p Y μ probeTime C) ∧
  (∃ (w : ℕ → ℕ) (ν : FiniteMeasure Heat), StrictMono w ∧ PlaneLimit atTop w p Y ν) ∧
  ∀ (w : ℕ → ℕ) (ν : FiniteMeasure Heat), Tendsto w atTop atTop →
    PlaneLimit atTop w p Y ν → GapLaw p Y μ w ν

theorem consequent (f : Replicas.Profile l P) (a : RealizesPair l (diag i) Y)
    (h : Fast (Stress.rect P) z d (pref d) μ) (r : 0 < d)
    (u : 0 < μ) (e : EarlyBound Y) : Conclusions (diag i) Y μ := by
  have b := initial f a h r u e
  have t := late_test f a h r u e
  obtain ⟨K,k⟩ := window a b u t
  exact ⟨b,t,⟨K,k⟩,continuum_compact a b,fun _ _ l g => law_gap u k l g⟩

theorem uniform_gap (h : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → EarlyBound Y → Conclusions (diag i) Y μ := by
  obtain ⟨P,z,d,μ,f,v,_,w,p⟩ := h
  exact ⟨μ,w,fun _ _ a e => consequent f a p v w e⟩

theorem one_state (h : Scalar l 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → EarlyBound Y → Conclusions (diag i) Y μ ∧ Tail (diag i) Y μ := by
  obtain ⟨P,z,d,μ,f,v,b,w,p⟩ := h
  obtain rfl : d = 1 := by omega
  exact ⟨μ,w,fun _ _ a e => ⟨consequent f a p v w e,tail_estimate f a p w e⟩⟩

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectSignal -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

def signal (ν : FiniteMeasure Heat) :=
  Five.Exterior.Strip.physical ν 2 - 2*Five.Exterior.Strip.physical ν 3 +
    Five.Exterior.Strip.physical ν 4

lemma read_two (e : PlaneLimit atTop w p Y ν) :
    Tendsto (fun n => row p Y (w n) 2) atTop (𝓝 (Five.Exterior.Strip.physical ν 2)) := by
  have h := law_values e 1; norm_num at h; exact h

lemma signal_limit (e : PlaneLimit atTop w p Y ν) :
    Tendsto (fun n => curve (row p Y (w n)) 2) atTop (𝓝 (signal ν)) := by
  have b : Tendsto (fun n => row p Y (w n) 3) atTop (𝓝 (Five.Exterior.Strip.physical ν 3)) := by
    have h := law_values e 2; norm_num at h; exact h
  have c : Tendsto (fun n => row p Y (w n) 4) atTop (𝓝 (Five.Exterior.Strip.physical ν 4)) := by
    have h := law_values e 3; norm_num at h; exact h
  exact ((read_two e).sub (b.const_mul 2)).add c

lemma signal_algebra {u v z : ℝ} (h : z ≤ v) (a : 0 ≤ u) (z₀ : 0 ≤ z)
    (b : (u-v)^2 ≤ u * (u - 2*v + z)) :
    0 < u - 2*v + z ↔ z < u := by
  constructor
  · intro g;linarith
  intro g
  have k : 0 < u-v := by
    by_contra! e
    have p : 0 < u := by linarith
    have y : u * (u - 2*v + z) < 0 := mul_neg_of_pos_of_neg p (by linarith)
    exact (sq_nonneg _).not_gt (b.trans_lt y)
  exact pos_of_mul_pos_right ((sq_pos_of_pos k).trans_le b) a

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectDetect -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

lemma read_three (e : PlaneLimit atTop w p Y ν) :
    Tendsto (fun n => row p Y (w n) 3) atTop (𝓝 (Five.Exterior.Strip.physical ν 3)) := by
  have h := law_values e 2; norm_num at h; exact h

theorem detects (a : RealizesPair l p Y) (e : PlaneLimit atTop w p Y ν)
    (h : Tendsto w atTop atTop) :
    Cutoff.Words.Reconstruct.Excited (TimeSector.model ν) ↔ 0 < signal ν := by
  have r := read_two e
  have s := read_three e
  have t := law_values e 3
  norm_num at t
  have d := h.eventually (eventually_ge_atTop 2)
  rw [TimeSector.scalar_excited,(spectral_laplace ν).positive_iff (by norm_num : (0:ℝ) < 2),
    show (2:ℝ)*2=4 by norm_num]
  symm
  refine signal_algebra ?_ ?_ ?_ ?_
  · apply le_of_tendsto_of_tendsto t s
    filter_upwards [d] with n q
    exact ConnectedPair.reading_le a (by decide) (by omega)
  · apply ge_of_tendsto r
    filter_upwards [d] with n q
    exact (a.positive (room (show 2 ≤ w n + 2 by omega))).1
  · apply ge_of_tendsto t
    filter_upwards [d] with n q
    exact (a.positive (room (show 4 ≤ w n + 2 by omega))).1
  apply le_of_tendsto_of_tendsto ((r.sub s).pow 2) (r.mul (signal_limit e))
  filter_upwards [d] with n q
  exact ConnectedPair.slope_sq a q

end YMCS.Marked.ThermalBound
end

end

/- HeatDefectFull -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.ThermalBound
open Torus Torus.Rigid
open Slab (FiniteRow traceRead slab rowData)
variable (R : FiniteRow)
variable {a b c d e m n k j l q r u v : ℕ} {s t x y : ℝ}

open Cyclic CircleCubes TimeDifferences Orbit
open Sewing (atTime at_time)
open ThermalRigidity (period)
variable {i : Axis} {Y : Samples 2 → ℂ} {P : Period → ℝ} {G : Filter (Mesh 1)}
variable (B : Orbit.Frame)

open ObservableGap (curve)
open Five.Exterior
variable {z μ C : ℝ}

open Five.Exterior.LimitRank (Result pref Fast Accuracy)

open Torus.ObservationGrid (Candidate relative)
variable {L W : ℝ}

open Real
variable {F : ℕ → ℝ}

open ThermalPair MeasureTheory CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open scoped NNReal ENNReal
variable {p : Label} {M w : ℕ → ℕ} {ν : FiniteMeasure Heat}

def Full (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ ν : FiniteMeasure Heat, PlaneLimit atTop id p Y ν ∧ GapLaw p Y μ id ν ∧
    (Cutoff.Words.Reconstruct.Excited (TimeSector.model ν) ↔ 0 < signal ν)

theorem full_iff (a : RealizesPair l p Y) (b : Conclusions p Y μ) :
    Full p Y μ ↔ ∃ F, CircleCubes.Values p Y F := by
  obtain ⟨t,_,_,⟨w,ν,h,z⟩,c⟩ := b
  constructor
  · rintro ⟨η,g,⟨_,u,_⟩,_⟩
    exact Gapped.integer (μ:=μ) ⟨η,g,u⟩
  rintro ⟨F,hF⟩
  have g := full_limit a t hF (determines_law z h.tendsto_atTop hF)
  exact ⟨ν,g,c id ν tendsto_id g,detects a g tendsto_id⟩

theorem recover (a : RealizesPair l p Y) (u : 0 < μ)
    (b : Conclusions p Y μ) (f : Curvatures p Y F) :
    Full p Y μ ↔ ∃ V, Tendsto (fun n => row p Y n (probeTime n)) atTop (𝓝 V) := by
  constructor
  · rintro ⟨ν,_,⟨q,_⟩,_⟩
    exact ⟨_,q⟩
  rintro ⟨V,v⟩
  have t := b.2.1
  obtain ⟨ν,_,_,_,g⟩ := ConnectedPair.connected_sector a f u t.triple
  have z : OffsetYM.Anchored p Y :=
    ⟨_,(ConnectedPair.anchor_iff a f u t (g _ t).1 V).mpr v⟩
  exact (full_iff a b).mpr (OffsetYM.absolute a f
    ((EliminateDrift.pair_iff_triple a (initial_budget a b.1) u).mpr t.triple) u z)

theorem rank_one_full (a : RealizesPair l p Y) (u : 0 < μ)
    (b : Conclusions p Y μ) (d : Tail p Y μ) (f : Curvatures p Y F) :
    ∃ ν : FiniteMeasure Heat, PlaneLimit atTop id p Y ν ∧ ClovDiff.Clean ν μ ∧
      (Cutoff.Words.Reconstruct.Excited (TimeSector.model ν) ↔ 0 < F 2) := by
  have q := d.zero u a
  obtain ⟨ν,g,⟨t,z,_⟩,v⟩ := (recover a u b f).mpr ⟨_,q⟩
  have y := tendsto_nhds_unique t q
  rw [tendsto_nhds_unique (f 2 (by decide)) (signal_limit g)]
  exact ⟨ν,g,⟨atom_null y,z⟩,v⟩

end YMCS.Marked.ThermalBound
end

end

/- LocalVolumeRecenter -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}

def pair (u β : ℝ) (l : ℕ) (i : Axis) (x y : Site N) :=
  expectation β l (fun U => localQ u β l (diag i) x U * localQ u β l (diag i) y U)

set_option maxHeartbeats 600000 in
lemma generic_shift (v : 0 ≤ β) (l : ℕ) (f g : Field N → ℂ) (hf : Continuous f) (hg : Continuous g)
    (p : expectation β l f = 0) (q : expectation β l g = 0) (t : ℂ) :
    expectation β l (fun U => (f U+t)*(g U+t)) =
      expectation β l (fun U => f U*g U) + t^2 := by
  have h := LengthChange.nz v l N
  have integ (a : Field N → ℂ) (z : Continuous a) :
      Integrable (fun U => density β l U * a U) (prior N) :=
    ((density_continuous _ _).mul z).integrable_of_hasCompactSupport (.of_compactSpace _)
  have identity (U : Field N) : density β l U * ((f U+t)*(g U+t)) =
      density β l U * (f U*g U) + density β l U * f U * t +
      density β l U * g U * t + density β l U * t^2 := by ring
  have e := integ _ (hf.mul hg)
  have a := (integ _ hf).mul_const t
  have b := (integ _ hg).mul_const t
  change expectation β l (fun U => (f U+t)*(g U+t)) = _
  unfold expectation
  simp only [identity]
  erw [integral_add ((e.add a).add b) ((density_integrable _ _).mul_const _),
    integral_add (e.add a) b,integral_add e a,integral_mul_const,integral_mul_const,
    integral_mul_const,show (∫ U, density β l U ∂prior N) = Z N β l from rfl,
    add_div,add_div,add_div,mul_div_cancel_left₀ _ h, mul_div_right_comm _ t, mul_div_right_comm _ t]
  change expectation β l (fun U => f U*g U) + expectation β l f*t + expectation β l g*t + t^2 = _
  rw [show expectation β l f = 0 from p,show expectation β l g = 0 from q]
  simp only [zero_mul,add_zero]
  rfl

lemma shifted_pair (v : 0 ≤ β) (u : ℝ) (l : ℕ) (i : Axis) (x y : Site N) (t : ℂ) :
    expectation β l (fun U => (localQ u β l (diag i) x U + t) *
      (localQ u β l (diag i) y U + t)) = pair u β l i x y + t^2 :=
  generic_shift v l _ _ (local_cont _ _ _ _ _) (local_cont _ _ _ _ _)
    (localQ_zero _ _ _ (LengthChange.nz v l N)) (localQ_zero _ _ _ (LengthChange.nz v l N)) t

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeTransfer -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

def patch (u β : ℝ) (l : ℕ) (i : Axis) (x y : Site (rect a b r r)) (V : Port a b r) :=
  test u β l (diag i) x V * test u β l (diag i) y V

lemma patch_cont (u β : ℝ) (l : ℕ) (i : Axis) (x y : Site (rect a b r r)) :
    Continuous (patch u β l i x y) :=
  (LengthChange.test_cont _ _ _ _ x).mul (LengthChange.test_cont _ _ _ _ y)

lemma one_shift (q : Match x X) (g : margin r 2 x)
    (u β : ℝ) (l : ℕ) (i : Axis) (U : Field (rect a b r s)) :
    test u β l (diag i) x (LengthChange.front (N:=rect a b r s) (LengthChange.count a b r s) U) =
      localQ u β l (diag i) X U + LengthChange.change u β l (diag i) (rect a b r r) (rect a b r s) := by
  refine (congrArg (fun z => (z-target β l (diag i) x)/(u:ℂ)^3)
    (LengthChange.same_clover (β:=β) q g U (diag i))).trans ?_
  rw [localQ,LengthChange.change,target_const _ _ _ X 0,target_const _ _ _ x 0,← add_div]
  congr 1
  abel

set_option maxHeartbeats 500000 in
lemma patch_mean (v : 0 ≤ β) (q : Match x X) (t : Match y Y')
    (g : margin r 2 x) (h : margin r 2 y) (u : ℝ) (l : ℕ) (i : Axis) :
    avg (N:=rect a b r s) (LengthChange.count a b r s) β l (patch u β l i x y) = pair u β l i X Y' +
      (LengthChange.change u β l (diag i) (rect a b r r) (rect a b r s))^2 := by
  rw [avg,← shifted_pair v]
  apply congrArg (expectation β l)
  funext U
  exact congrArg₂ (· * ·) (one_shift q g u β l i U) (one_shift t h u β l i U)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCost -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

def cost (u β : ℝ) (l : ℕ) (i : Axis) (x y : Site (rect a b r r)) :=
  max |LengthChange.reflected u β l (diag i) x|
      |square (N:=rect a b r r) (LengthChange.count a b r r) β l (patch u β l i x y)|

def fee (q : ℝ) := Real.sqrt q + q

lemma pay {p q : ℂ} {A B D H : ℝ} (h : ‖p+q^2‖^2 ≤ A*D) (k : ‖q‖^2 ≤ B*D)
    (a : |A| ≤ H) (b : |B| ≤ H) : ‖p‖ ≤ fee (H * |D|) := by
  have z {x : ℝ} (u : |x| ≤ H) : x*D ≤ H*|D| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right u (abs_nonneg _))
  have e := Real.sqrt_le_sqrt (h.trans (z a))
  rw [Real.sqrt_sq (norm_nonneg _)] at e
  have c := k.trans (z b)
  have y := norm_sub_le (p+q^2) (q^2)
  rw [add_sub_cancel_right,norm_pow] at y
  exact y.trans (add_le_add e c)

set_option maxHeartbeats 500000 in
theorem local_change (v : 0 ≤ β) (q : Match x X) (t : Match y Y')
    (g : margin r 2 x) (h : margin r 2 y) (u : ℝ) (l : ℕ) (i : Axis) :
    ‖pair u β l i X Y' - pair u β l i x y‖ ≤
    fee (cost u β l i x y * |price β l a b r s|) := by
  have p := LengthChange.change_bound v l a b r s _ (patch_cont u β l i x y)
  have w : Match x x := ⟨rfl,rfl,rfl⟩
  have z : Match y y := ⟨rfl,rfl,rfl⟩
  rw [patch_mean v q t g h,patch_mean v w z g h,
    show LengthChange.change u β l (diag i) (rect a b r r) (rect a b r r) = 0 by simp [LengthChange.change],
    zero_pow (by decide : 2 ≠ 0),add_zero,add_sub_right_comm] at p
  exact pay p (LengthChange.diagonal v q g u l (diag i)) (le_max_right _ _) (le_max_left _ _)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeAxes -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

def site (N : Shape) (e : Axis) (k : ℕ) : Site N :=
  fun d => if d = e then (k : ZMod (N d).val) else 0

def two (u β : ℝ) (l : ℕ) (i e : Axis) (k : ℕ) (N : Shape) :=
  pair u β l i (site N e k) 0

lemma cycle_point (N : Shape) (e : Axis) (k : ℕ) :
    Rigid.turn cyc N (site (N ∘ cyc) e k) = site N (cyc e) k := by
  funext d
  obtain ⟨j,rfl⟩ := cyc.surjective d
  rw [look]
  simp [site]
  rfl

lemma clover_turn (U : Field N) (x : Site (N ∘ cyc)) (u β : ℝ) (l : ℕ) (i : Axis) :
    localQ u β l (diag i) x (axisMap cyc U) =
      localQ u β l (diag (cyc i)) (Rigid.turn cyc N x) U := by
  rw [localQ,localQ,target_const _ _ _ x 0,target_const _ _ _ (Rigid.turn cyc N x) 0,diag_cycle]
  simp only [Y,Cyclic.diag,clover_cycle]

lemma rotate (N : Shape) (e i : Axis) (k : ℕ) (u β : ℝ) (l : ℕ) :
    two u β l i e k (N ∘ cyc) = two u β l (cyc i) (cyc e) k N := by
  have h : Rigid.turn cyc N 0 = 0 := by
    funext d
    obtain ⟨j,rfl⟩ := cyc.surjective d
    rw [look]; rfl
  unfold two pair
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β l)
    (fun U => localQ u β l (diag i) (site (N ∘ cyc) e k) U * localQ u β l (diag i) 0 U)
    ((local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _))]
  simp only [clover_turn,cycle_point,h]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeOffset -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

def pushSite (N : Shape) (e : Axis) (k t : ℕ) :=
  site N e k + site N 2 t

lemma translate (N : Shape) (i e : Axis) (k t : ℕ) (u β : ℝ) (l : ℕ) :
    pair u β l i (pushSite N e k t) (site N 2 t) = two u β l i e k N := by
  let f := fun U => localQ u β l (diag i) (site N e k) U * localQ u β l (diag i) (0:Site N) U
  have c : Continuous f := (local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _)
  have h := same_expectation (slide_law (site N 2 t)) (fun U => density_slide _ U β l) f c
  simp only [f,ThermalBound.local_slide,zero_add] at h
  exact h.symm

lemma clock (N : Shape) (e : Axis) (k t : ℕ) :
    pushSite N e k t 2 = ((if (2:Axis) = e then k else 0) + t : ℕ) := by
  by_cases h : (2:Axis) = e <;> simp [pushSite,site,h]

lemma time_val (N : Shape) (e : Axis) (k t : ℕ) (v : k+t < (N 2).val) :
    (pushSite N e k t 2).val = (if (2:Axis) = e then k else 0) + t := by
  rw [clock]
  exact ZMod.val_natCast_of_lt (by split <;> omega)

lemma fits {t : ℕ} (h : 2 ≤ t) (p : k+t+2 < r) (e : Axis) :
    margin r 2 (pushSite (rect a b r r) e k t) := by
  have g : k+t < (rect a b r r 2).val := by rw [LengthChange.count]; omega
  rw [margin,time_val _ _ _ _ g]
  split <;> omega

lemma matched {t : ℕ} (p : k+t+2 < r) (e : Axis) :
    Match (pushSite (rect a b r r) e k t) (pushSite (rect a b r s) e k t) := by
  have g : k+t < (rect a b r r 2).val := by rw [LengthChange.count];omega
  have h : k+t < (rect a b r s 2).val := by rw [LengthChange.count];omega
  exact ⟨rfl,rfl,(time_val _ _ _ _ g).trans (time_val _ _ _ _ h).symm⟩

lemma flat (N : Shape) (e : Axis) (t : ℕ) : pushSite N e 0 t = site N 2 t := by
  have h : site N e 0 = 0 := by funext j; simp [site]
  rw [pushSite,h,zero_add]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeLattice -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

def mirrors (u β : ℝ) (l a b r : ℕ) (i e : Axis) (k t : ℕ) :=
  cost u β l i (pushSite (rect a b r r) e k t) (site (rect a b r r) 2 t)

theorem compare (v : 0 ≤ β) (l a b r s : ℕ) (i e : Axis) (k t : ℕ)
    (w : 2 ≤ t) (h : k+t+2 < r) (u : ℝ) :
    ‖two u β l i e k (rect a b r s) - two u β l i e k (rect a b r r)‖ ≤
      fee (mirrors u β l a b r i e k t * |price β l a b r s|) := by
  have q : 0+t+2 < r := by omega
  have v₁ := matched (a:=a) (b:=b) (s:=s) q e
  have v₂ := fits (a:=a) (b:=b) w q e
  rw [flat,flat] at v₁
  rw [flat] at v₂
  rw [← translate _ _ _ _ t,← translate _ _ _ _ t]
  exact local_change v (matched h e) v₁ (fits w h e) v₂ u l i

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSides -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}

def unit (w : Mesh 1) := Orbit.ticks (1/3) w
def cut (w : Mesh 1) (c : ℕ) := unit w * c - 1
def full (w : Mesh 1) (c : ℕ) := side (cut w c) (cut w c)
def length (c : ℕ) := (2:ℝ)*c/3

lemma unit_big (w : Mesh 1) : 2 ≤ unit w := Orbit.ticks_big _ _

lemma cut_eq (w : Mesh 1) (p : 0 < c) : cut w c + 1 = unit w*c := by
  have := (unit_big w).trans (Nat.le_mul_of_pos_right _ p)
  unfold cut;omega

lemma full_eq (w : Mesh 1) (p : 0 < c) : full w c = 2*(unit w*c) := by
  have := cut_eq w p
  unfold full side;omega

lemma full_big (w : Mesh 1) (c : ℕ) : 2 ≤ full w c := by unfold full side;omega

lemma half_eq (w : Mesh 1) (p : 0 < c) (q : c ≤ d) :
    side (cut w c) (cut w (2*d-c)) = full w d := by
  have h := cut_eq w (by omega : 0 < 2*d-c)
  have e := cut_eq w p
  have y := Nat.mul_le_mul_left (unit w) (by omega : c ≤ 2*d)
  rw [Nat.mul_sub,show unit w * (2*d) = 2*(unit w*d) by ring] at h
  rw [show unit w * (2*d) = 2*(unit w*d) by ring] at y
  rw [full_eq w (by omega)]
  unfold side;omega

lemma inside (w : Mesh 1) (h : k+4 ≤ c) :
    unit w*k + unit w + 2 < cut w c := by
  have x := Nat.mul_le_mul_left (unit w) h
  rw [Nat.mul_add,Nat.mul_comm _ 4] at x
  have := unit_big w
  unfold cut;omega

lemma positive (p : 0 < c) : 0 < length c := by unfold length;positivity

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeRatio -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}

lemma ratio {x y w D ε : ℝ} (h : 1 ≤ D) (q : ε ≤ D/2)
    (a : |x-D| ≤ ε) (b : |y-D| ≤ ε) (c : |w-D| ≤ ε) :
    |x*y/w^2-1| ≤ 16*ε := by
  have u := ThermalBound.box_range (by linarith : 0 < D) q a b
  have v := ThermalBound.box_range (by linarith : 0 < D) q c c
  have e := (abs_nonneg _).trans a
  rw [abs_le] at c
  have p : 0 < w := by linarith
  have l : D ≤ 4*w^2 := by nlinarith [sq_nonneg (w-1/2)]
  have j := mul_le_mul_of_nonneg_right l e
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ (by positivity),
    sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  constructor <;> nlinarith only [u.1,u.2,v.1,v.2,j]

lemma ratio_identity (P : Period → ℝ) (X Y U V z : ℝ) :
    LengthChange.factor P X Y U V =
      LimitRank.Z (Stress.rect P) z U X Y * LimitRank.Z (Stress.rect P) z V X Y /
      LimitRank.Z (Stress.rect P) z ((U+V)/2) X Y ^ 2 - 1 := by
  rw [LengthChange.factor,LimitRank.Z,LimitRank.Z,LimitRank.Z,← exp_add,
    ← exp_nat_mul,← exp_sub]
  simp only [LimitRank.excess]
  congr 2
  push_cast
  ring

def band (n c : ℕ) := n ≤ c ∧ c ≤ 5*n

lemma in_band (u : n ≤ c) (v : c ≤ 10*n) :
    length c ∈ Set.Icc ((n:ℝ)/2) (20*((n:ℝ)/2)) := by
  have h : (n:ℝ) ≤ c := by exact_mod_cast u
  have b : (c:ℝ) ≤ 10*n := by exact_mod_cast v
  unfold length
  constructor <;> linarith

lemma midpoint (h : c ≤ d) : (length c + length (2*d-c))/2 = length d := by
  unfold length
  rw [Nat.cast_sub (by omega : c ≤ 2*d)]
  push_cast;ring

end YMCS.Marked.BoxControl
end

end

/- LocalVolumePrice -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}

def priceAt (P : Period → ℝ) (a b c d : ℕ) :=
  LengthChange.factor P (length a) (length b) (length c) (length (2*d-c))

def small (r : ℕ) (μ : ℝ) (n : ℕ) := pref r * exp (-μ*((n:ℝ)/2))

theorem cheap (g : Fast (Stress.rect P) z r (pref r) μ) (v : 0 < μ) (p : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ a b c d, band n a → band n b → band n c → band n d →
      c ≤ d → |priceAt P a b c d| ≤ 16*small r μ n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).const_mul (pref r))
  rw [mul_zero] at y
  have w : Tendsto (small r μ) atTop (𝓝 0) := y.congr fun n => by
    rw [small,← exp_nat_mul];congr 2;ring
  have k : (1:ℝ) ≤ r := by exact_mod_cast p
  filter_upwards [h.eventually (g 20),w.eventually
    (gt_mem_nhds (by linarith : 0 < (r:ℝ)/2))] with n u t
  intro a b c d x₁ x₂ x₃ x₄ j
  unfold band at *
  have q := in_band x₁.1 (by omega)
  have b₁ := in_band x₂.1 (by omega)
  rw [priceAt,ratio_identity P _ _ _ _ z,midpoint j]
  exact ratio k t.le
    (u _ (in_band x₃.1 (by omega)) _ q _ b₁)
    (u _ (in_band (by omega) (by omega)) _ q _ b₁)
    (u _ (in_band x₄.1 (by omega)) _ q _ b₁)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeMesh -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

def fine := LengthChange.base LengthChange.unitBox ⊓ comap Mesh.a (𝓝[>] (0:ℝ))

lemma fine_live : fine.NeBot :=
  LengthChange.realizable (show LengthChange.unitBox ∈ sizes from fun _ => one_pos) le_rfl

lemma shrinks : Tendsto Mesh.a fine (𝓝 0) :=
  (show Tendsto thermalNode (LengthChange.base LengthChange.unitBox)
    (𝓝 (0,LengthChange.unitBox)) from tendsto_comap).fst_nhds.mono_left inf_le_left

lemma count_limit (p : 0 < c) :
    Stress.tracks (fun w : Mesh 1 => w.a) fine (fun w => full w c) (length c) := by
  have h := Orbit.ticks_limit shrinks (by norm_num : (0:ℝ) < 1/3)
  refine (show Tendsto (fun w => 2*(w.a*(unit w:ℝ))*c) fine (𝓝 (length c)) by
    have e := (h.const_mul 2).mul_const (c:ℝ)
    rw [show (2:ℝ)*(1/3)*c=length c by unfold length;ring] at e
    exact e).congr fun w => ?_
  dsimp only
  rw [full_eq w p]
  push_cast;ring

def quoted (l a b c d : ℕ) (w : Mesh 1) := price (beta 1 w.a) l (full w a) (full w b)
  (cut w c) (cut w (2*d-c))

theorem price_limit (f : Replicas.Profile l P) (h : 0 < a) (t : 0 < b)
    (u : 0 < c) (q : c ≤ d) :
    Tendsto (quoted l a b c d) fine (𝓝 (priceAt P a b c d)) :=
  LengthChange.factor_limit (D:=id) (R:=fun w => cut w c) (V:=fun w => cut w (2*d-c))
    f shrinks (positive h) (positive t) (positive u) (positive (by omega : 0 < 2*d-c))
    (count_limit h) (count_limit t) (count_limit u) (count_limit (by omega : 0 < 2*d-c))

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSeries -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

lemma fee_mono {u v : ℝ} (h : u ≤ v) : fee u ≤ fee v :=
  add_le_add (Real.sqrt_le_sqrt h) h

def power (μ : ℝ) (n : ℕ) := exp (-(μ/8))^n

def ceiling (C : ℝ) (r : ℕ) (μ : ℝ) (n : ℕ) :=
  (C*32*pref r) * power μ n ^ 2

lemma join (C : ℝ) (r : ℕ) (μ : ℝ) (n : ℕ) :
    (C*exp (μ*((n:ℝ)/4))) * (32*small r μ n) = ceiling C r μ n := by
  rw [ceiling,small,power,← exp_nat_mul,sq,← exp_add]
  calc
    _ = (C*32*pref r)*(exp (μ*((n:ℝ)/4))*exp (-μ*((n:ℝ)/2))) := by ring
    _ = _ := by rw [← exp_add];congr 2;ring

lemma series (C : ℝ) (r : ℕ) (v : 0 < μ) :
    Summable (fun n => fee (ceiling C r μ n)) := by
  have q : exp (-(μ/8)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have z : 0 < exp (-(μ/8)) := exp_pos _
  have a := (summable_geometric_of_lt_one z.le q).mul_left (Real.sqrt (C*32*pref r))
  have b := (summable_geometric_of_lt_one (sq_nonneg (exp (-(μ/8))))
    (by nlinarith)).mul_left (C*32*pref r)
  refine (a.add b).congr fun n => ?_
  simp only [fee,ceiling,power]
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (by positivity),← pow_mul,
    ← pow_mul,mul_comm (2:ℕ)]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeMirrors -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

def sampleCost (l k a b c : ℕ) (i e : Axis) (w : Mesh 1) :=
  mirrors w.a (beta 1 w.a) l (full w a) (full w b) (cut w c) i e (unit w*k) (unit w)

def Controlled (l k : ℕ) (μ C : ℝ) :=
  0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c, band n a → band n b → band n c →
    ∀ i e, ∀ᶠ w in fine, sampleCost l k a b c i e w ≤ C*exp (μ*((n:ℝ)/4))

def MirrorTest (l : ℕ) := ∀ j (μ : ℝ), 0 < μ → ∃ C, Controlled l (3*j+1) μ C

def Payable (l k : ℕ) :=
  ∃ E : ℕ → ℝ, Summable E ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c d,
    band n a → band n b → band n c → band n d → c ≤ d →
    ∀ i e, ∀ᶠ w in fine, fee (sampleCost l k a b c i e w * |quoted l a b c d w|) ≤ E n

theorem payable (f : Replicas.Profile l P) (g : Fast (Stress.rect P) z r (pref r) μ)
    (v : 0 < μ) (p : 0 < r) (b₀ : Controlled l k μ C) : Payable l k := by
  obtain ⟨x,h⟩ := b₀
  refine ⟨_,series C r v,?_⟩
  filter_upwards [h,cheap g v p,eventually_gt_atTop 0] with n t u w
  intro a b c d A B D H q i e
  have y := u a b c d A B D H q
  have j := price_limit f (w.trans_le A.1) (w.trans_le B.1) (w.trans_le D.1) q
  have z : 0 < small r μ n := mul_pos (LimitRank.pref_pos _) (exp_pos _)
  have m := j.abs.eventually (gt_mem_nhds (show |priceAt P a b c d| < 32*small r μ n by linarith))
  filter_upwards [t a b c A B D i e,m] with W a₁ a₂
  apply fee_mono
  rw [← join]
  exact mul_le_mul a₁ a₂.le (abs_nonneg _) (by positivity)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeRecord -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

def record (l k a b c : ℕ) (i e : Axis) (w : Mesh 1) :=
  two w.a (beta 1 w.a) l i e (unit w*k) (dim (full w c) (full w a) (full w b))

lemma turn (l k a b c : ℕ) (i e : Axis) (w : Mesh 1) :
    record l k b c a i e w = record l k a b c (cyc i) (cyc e) w := by
  have y : dim (full w a) (full w b) (full w c) =
      (dim (full w c) (full w a) (full w b)) ∘ cyc := by
    funext f;fin_cases f <;> rfl
  unfold record
  rw [y,rotate]

lemma lengthen (h : k+4 ≤ c) (v : c ≤ d) (l a b : ℕ) (i e : Axis) (w : Mesh 1) :
    ‖record l k a b d i e w - record l k a b c i e w‖ ≤
      fee (sampleCost l k a b c i e w * |quoted l a b c d w|) := by
  have z : 0 ≤ beta 1 w.a := by have := w.pos;unfold beta;positivity
  rw [record,record,← half_eq w (by omega : 0 < c) v]
  exact compare z l (full w a) (full w b) _ _ i e _ _ (unit_big w) (inside w h) w.a

def Stable (l k : ℕ) (E : ℕ → ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ a b c d,
    band n a → band n b → band n c → band n d → c ≤ d →
    ∀ i e, ∀ᶠ w in fine, ‖record l k a b d i e w - record l k a b c i e w‖ ≤ E n

lemma stable (h : Payable l k) : ∃ E, Summable E ∧ Stable l k E := by
  obtain ⟨E,r,t⟩ := h
  refine ⟨E,r,?_⟩
  filter_upwards [t,eventually_ge_atTop (k+4)] with n y v
  intro a b c d A B D H p i e
  exact (y a b c d A B D H p i e).mono fun w u =>
    (lengthen (v.trans D.1) p l a b i e w).trans u

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeLoop -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

def stepOK (l k n : ℕ) (B : ℝ) :=
  ∀ a b c d, band n a → band n b → band n c → band n d → c ≤ d →
    ∀ i e, ∀ᶠ w in fine, ‖record l k a b d i e w - record l k a b c i e w‖ ≤ B

lemma first (t : stepOK l k n H) (A : band n a) (B : band n b) (D : band n c)
    (J : band n d) (h : a ≤ d) (i e : Axis) :
    ∀ᶠ w in fine, ‖record l k d b c i e w - record l k a b c i e w‖ ≤ H := by
  obtain ⟨x,rfl⟩ := cyc.surjective i
  obtain ⟨y,rfl⟩ := cyc.surjective e
  filter_upwards [t b c a d B D A J h x y] with w u
  rwa [turn l k d b c,turn l k a b c] at u

lemma second (t : stepOK l k n H) (A : band n a) (B : band n b) (D : band n c)
    (J : band n d) (h : b ≤ d) (i e : Axis) :
    ∀ᶠ w in fine, ‖record l k a d c i e w - record l k a b c i e w‖ ≤ H := by
  obtain ⟨x,rfl⟩ := cyc.surjective i
  obtain ⟨y,rfl⟩ := cyc.surjective e
  filter_upwards [first t B D A J h x y] with w u
  rwa [turn l k a d c,turn l k a b c] at u

lemma loop (t : stepOK l k n H) (A : band n a) (J : band n d) (h : a ≤ d) (i e : Axis) :
    ∀ᶠ w in fine, ‖record l k d d d i e w - record l k a a a i e w‖ ≤ 3*H := by
  filter_upwards [first t A A A J h i e,second t J A A J h i e,
    t d d a d J J A J h i e] with w x y z
  have p := norm_sub_le_norm_sub_add_norm_sub (record l k d d a i e w)
    (record l k d a a i e w) (record l k a a a i e w)
  have q := norm_sub_le_norm_sub_add_norm_sub (record l k d d d i e w)
    (record l k d d a i e w) (record l k a a a i e w)
  linarith only [p,q,x,y,z]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumePlace -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

def arm (p : 0 < a) : Arm (id : Mesh 1 → Mesh 1) fine :=
  ⟨fun w => full w a,fun w => full_big w a,length a,positive p,count_limit p⟩

def observation (p : 0 < a) (q : 0 < c) (k : ℕ) (w : Mesh 1) : Observation 1 2 :=
  ⟨rectangle (arm q) (arm p) (arm p) w,![site _ 2 (unit w*k),0],fun _ _ => 0⟩

def targetPoint (a c k : ℕ) : Samples 2 :=
  (![length a,length a,length c],fun j i => if j=0 ∧ i=2 then (k:ℝ)/(2*c) else 0)

lemma actual_read (p : 0 < a) (q : 0 < c) (k l : ℕ) (i : Axis) (w : Mesh 1) :
    localRead l (CircleCubes.marks (diag i)) (observation p q k w) = record l k a a c i 2 w := by
  rw [ThermalBound.marks_diag]
  simp only [localRead,prodMean,Fin.prod_univ_two]
  rfl

lemma coordinate (p : 0 < a) (q : 0 < c) (h : k < 2*c) (w : Mesh 1) :
    (Torus.sample (observation p q k w)).2 = (targetPoint a c k).2 := by
  have y : ((observation p q k w).grid.sides 2).val = 2*(unit w*c) :=
    (height (full w a) (full w a) (by have := full_big w c;omega : 0 < full w c)).trans
      (full_eq w q)
  have l : 0 < unit w := lt_of_lt_of_le (by decide : 0 < 2) (unit_big w)
  have r : unit w*k < ((observation p q k w).grid.sides 2).val := by
    rw [y,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left h l
  funext j i
  fin_cases j
  · by_cases e : i = 2
    · subst i
      change (((↑(unit w*k) : ZMod ((observation p q k w).grid.sides 2).val).val:ℝ) /
        ((observation p q k w).grid.sides 2).val + ((0:ℤ):ℝ)) = (k:ℝ)/(2*c)
      rw [ZMod.val_natCast_of_lt r,y,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Int.cast_zero,add_zero]
      push_cast
      have t : 0 < (unit w:ℝ) := Nat.cast_pos.mpr l
      field_simp
    simp [Torus.sample,observation,site,e,targetPoint]
  simp [Torus.sample,observation,targetPoint]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeObservation -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

lemma observed (p : 0 < a) (q : 0 < c) (h : k < 2*c) :
    Tendsto (observation p q k) fine (approach fieldNode (targetPoint a c k)) := by
  have z := tendsto_comap_iff.mp (rect_limit (arm q) (arm p) (arm p) shrinks)
  exact tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_const_nhds.congr fun w => (coordinate p q h w).symm)))

def width (n : ℕ) := 3*(n+6)
def shorter (n : ℕ) := 3*(n+5-probeTime n)

lemma length_width (n : ℕ) : length (width n) = 2*CircleCubes.half n := by
  simp only [length,width,CircleCubes.half,CircleCubes.depth]
  push_cast;ring

lemma point_eq (h : a+b+6 = 6*c) (v : b+3 = 3*k) (n : ℕ) :
    targetPoint (width n) c k = ThermalBound.locations (ThermalBound.box n) a b := by
  apply Prod.ext
  · change _ = Orbit.size _ (ThermalRigidity.period 3 (ThermalBound.gaps a b))
    rw [ThermalBound.total_units,h]
    funext i
    fin_cases i
    · exact length_width n
    · exact length_width n
    change length c = ((6*c:ℕ):ℝ)*(1/9)
    unfold length;push_cast;ring
  funext j e
  change (if j = 0 ∧ e = 2 then (k:ℝ)/(2*c) else 0) =
    (if e = 2 then (Sewing.start (ThermalBound.gaps a b) j:ℝ) /
      ThermalRigidity.period 3 (ThermalBound.gaps a b) else 0)
  rw [ThermalBound.total_units,h]
  fin_cases j
  · simp only [show (⟨0,by decide⟩ : Fin 2) = 0 by rfl,(ThermalBound.times a b).1,true_and,v]
    by_cases e' : e = 2
    · simp only [e',if_true]
      have : 0 < (c:ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast;field_simp;ring
    simp [e']
  simp [(ThermalBound.times a b).2]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeReal -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

theorem record_limit (g : RealizesPair l (diag i) Y) (h : a+b+6 = 6*c)
    (v : b+3 = 3*k) (n : ℕ) :
    Tendsto (fun w => (record l k (width n) (width n) c i 2 w).re) fine
      (𝓝 (Y (ThermalBound.locations (ThermalBound.box n) a b)).re) := by
  have w : 0 < width n := by unfold width;omega
  have y := observed w (by omega : 0 < c) (by omega : k < 2*c)
  rw [point_eq h v] at y
  have z := (g.2 _ (ThermalBound.distinct (ThermalBound.box n)
    (Orbit.positive_period (ThermalBound.gaps a b)) (Orbit.gaps (ThermalBound.gaps a b)))).2.comp y
  exact ((Complex.continuous_re.tendsto _).comp z).congr fun w => congrArg Complex.re
    (actual_read _ _ _ _ _ w)

lemma cube_limit (g : RealizesPair l (diag i) Y) (p : j ≤ n) :
    Tendsto (fun w => (record l (3*j+1) (width n) (width n) (width n) i 2 w).re) fine
      (𝓝 (row (diag i) Y n j)) := by
  let a := ThermalBound.steps n - (9*j+6)
  have e : a+9*j+6 = ThermalBound.steps n := by unfold a ThermalBound.steps;omega
  rw [← ThermalBound.cube_value e rfl]
  exact record_limit g (by unfold width ThermalBound.steps at *;omega) (by omega) n

lemma early_limit (g : RealizesPair l (diag i) Y) (n : ℕ) :
    Tendsto (fun w => (record l 1 (width n) (width n) (shorter n) i 2 w).re) fine
      (𝓝 (ThermalBound.early Y n (probeTime n))) := by
  have z := ThermalBound.fits (ThermalBound.near n).1
  have h := (ThermalBound.near n).1
  have e : ThermalBound.slack n (probeTime n)+0+6 = 6*shorter n := by
    unfold shorter
    unfold ThermalBound.steps at z
    omega
  exact record_limit g e rfl n

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSteps -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

lemma geometry (h : 12 ≤ n) :
    band n (width n) ∧ band n (width (n+1)) ∧ width n ≤ width (n+1) ∧
    band n (shorter n) ∧ shorter n ≤ width n := by
  have := ThermalBound.near n
  unfold band width shorter probeTime;omega

lemma dist_pass {f g : Mesh 1 → ℂ} {x y : ℝ}
    (a : Tendsto (fun w => (f w).re) fine (𝓝 x))
    (b : Tendsto (fun w => (g w).re) fine (𝓝 y))
    (v : ∀ᶠ w in fine, ‖g w-f w‖ ≤ H) :
    dist x y ≤ H := by
  haveI := fine_live
  rw [dist_comm,Real.dist_eq]
  refine le_of_tendsto (b.sub a).abs ?_
  filter_upwards [v] with w h
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

theorem finite_variation (g : RealizesPair l (diag i) Y) (v : Payable l (3*j+1)) :
    Summable (fun n => dist (row (diag i) Y n j) (row (diag i) Y (n+1) j)) := by
  obtain ⟨E,a,b⟩ := stable v
  refine (a.mul_left 3).of_norm_bounded_eventually_nat ?_
  filter_upwards [b,eventually_ge_atTop 12,eventually_ge_atTop j] with n h c t
  obtain ⟨A,B,u,_⟩ := geometry c
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact dist_pass (cube_limit g t) (cube_limit g (by omega : j ≤ n+1))
    (loop h A B u i 2)

theorem settles (g : RealizesPair l (diag i) Y) (v : Payable l (3*j+1)) :
    ∃ L : ℝ, Tendsto (fun n => row (diag i) Y n j) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (f:=fun n => row (diag i) Y n j) (finite_variation g v))

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCompanion -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

lemma companion (g : RealizesPair l (diag i) Y) (v : Payable l 1) :
    ∃ L : ℝ, Tendsto (fun n => row (diag i) Y n 0) atTop (𝓝 L) ∧
      Tendsto (fun n => ThermalBound.early Y n (probeTime n)) atTop (𝓝 L) := by
  obtain ⟨L,w⟩ := settles (j:=0) g v
  obtain ⟨E,a,b⟩ := stable v
  refine ⟨L,w,w.congr_dist ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ a.tendsto_atTop_zero
  filter_upwards [b,eventually_ge_atTop 12] with n h c
  obtain ⟨A,_,_,B,t⟩ := geometry c
  have y := dist_pass (early_limit g n) (cube_limit g (Nat.zero_le n))
    (h _ _ _ _ A A B A t i 2)
  first | exact y | exact (dist_comm _ _).le.trans y

theorem initial (g : RealizesPair l (diag i) Y) (v : Payable l 1) : EarlyBound Y := by
  obtain ⟨L,_,h⟩ := companion g v
  exact ⟨|L|+1,(h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ p => p.le⟩

def Regular (l : ℕ) := ∀ j, Payable l (3*j+1)

theorem regular (s : Scalar l r) (h : MirrorTest l) : Regular l := by
  obtain ⟨P,z,d,μ,f,b,_,u,t⟩ := s
  intro j
  obtain ⟨C,k⟩ := h j μ u
  exact payable f t u b k

theorem values (g : RealizesPair l (diag i) Y) (s : Regular l) :
    ∃ F, CircleCubes.Values (diag i) Y F := by
  choose F h using fun j => settles g (s j)
  exact ⟨F,fun j _ => h j⟩

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeFull -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

def Limit (p : Label) (Y : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ ν : FiniteMeasure Heat, CircleCubes.PlaneLimit atTop id p Y ν ∧
    ThermalBound.GapLaw p Y μ id ν ∧
    (Excited (model ν) ↔ 0 < ThermalBound.signal ν) ∧
    Tendsto (fun n => ObservableGap.curve (row p Y n) 2) atTop (𝓝 (ThermalBound.signal ν))

theorem complete_limit (s : Scalar l r) (h : Regular l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ := by
  obtain ⟨μ,u,c⟩ := ThermalBound.uniform_gap s
  refine ⟨μ,u,fun i Y a => ?_⟩
  have d := c i Y a (initial a (h 0))
  obtain ⟨ν,g,t,b⟩ := (ThermalBound.full_iff a d).mpr (values a h)
  exact ⟨d,ν,g,t,b,ThermalBound.signal_limit g⟩

theorem from_mirrors (s : Scalar l r) (h : MirrorTest l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ :=
  complete_limit s (regular s h)

theorem one_state (s : Scalar l 1) (h : Regular l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ), RealizesPair l (diag i) Y →
      ∃ ν : FiniteMeasure Heat, CircleCubes.PlaneLimit atTop id (diag i) Y ν ∧
      ClovDiff.Clean ν μ ∧ (Excited (model ν) ↔ 0 < ThermalBound.signal ν) := by
  obtain ⟨μ,u,c⟩ := ThermalBound.one_state s
  refine ⟨μ,u,fun i Y a => ?_⟩
  obtain ⟨d,w⟩ := c i Y a (initial a (h 0))
  obtain ⟨ν,g,⟨t,b,_⟩,v⟩ := (ThermalBound.full_iff a d).mpr (values a h)
  exact ⟨ν,g,⟨ThermalBound.atom_null (tendsto_nhds_unique t (w.zero u a)),b⟩,v⟩

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCommon -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

open CommonTime
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*} (A : CommonTime.Flow E) {v : I → E}
variable {labels : I → Axis} {fields : I → Samples 2 → ℂ}

theorem common_gap (s : Scalar l r) (h : Regular l)
    (g : generates A v)
    (a : ∀ i, RealizesPair l (diag (labels i)) (fields i))
    (u : ∀ i, Reads A (diag (labels i)) (fields i) (v i)) :
    ∃ μ : ℝ, 0 < μ ∧ CommonTime.Gap A μ := by
  obtain ⟨μ,p,c⟩ := complete_limit s h
  refine ⟨μ,p,(joint_triple A (labels:=diag ∘ labels) p g a u).mpr fun i => ?_⟩
  exact (c _ _ (a i)).1.2.1.triple

theorem active_gap (s : Scalar l r) (h : MirrorTest l)
    (g : generates A v) (e : Function.Injective (A.T 1))
    (a : ∀ i, RealizesPair l (diag (labels i)) (fields i))
    (u : ∀ i, Reads A (diag (labels i)) (fields i) (v i))
    (t : Witness (diag ∘ labels) fields) :
    Active A ∧ ∃ μ : ℝ, 0 < μ ∧ CommonTime.Gap A μ :=
  ⟨(CommonTime.witness A (labels:=diag ∘ labels) g e u).mpr t,
   common_gap A s (regular s h) g a u⟩

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSurplus -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

open Slab (FiniteRow)
open ThermalBound (raw mean term read startCost adjust adjusted)
variable (R : FiniteRow)

def excess (F : ℕ → ℝ) (n : ℕ) := F (n+n+n) - 2*F (n+n) + F n

lemma excess_sum (z : ℝ) (n : ℕ) :
    ∑ j, (z * R.E j)^n * ((z * R.E j)^n-1)^2 =
      excess (adjust R.sums z) n := by
  have y (x : ℝ) : (z*x)^n * ((z*x)^n - 1)^2 =
      z^(n+n+n) * x^(n+n+n) - 2*(z^(n+n)*x^(n+n)) + z^n*x^n := by
    simp only [pow_add,mul_pow]
    ring
  simp only [y,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    excess,Slab.FiniteRow.sums,adjust]

lemma upper_power (h : 0 ≤ z) (p : m ≤ n) (j : Fin R.size) :
    (z*R.E j)^m ≤ 1+Real.sqrt (excess (adjust R.sums z) n) := by
  have y := mul_nonneg h (R.pos j)
  rcases le_total (z*R.E j) 1 with b|b
  · exact (pow_le_one₀ y b).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have v := one_le_pow₀ b (n:=n)
  have w : ((z*R.E j)^n-1)^2 ≤ excess (adjust R.sums z) n := by
    rw [← excess_sum]
    refine (le_mul_of_one_le_left (sq_nonneg _) v).trans ?_
    exact single_le_sum (f:=fun i => (z*R.E i)^n*((z*R.E i)^n-1)^2)
      (fun i _ => mul_nonneg (pow_nonneg (mul_nonneg h (R.pos i)) n) (sq_nonneg _)) (mem_univ j)
  have t := Real.sqrt_le_sqrt w
  rw [Real.sqrt_sq (sub_nonneg.mpr v)] at t
  exact (pow_le_pow_right₀ b p).trans (by linarith)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeAdvance -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

open Slab (FiniteRow)
open ThermalBound (raw mean term read startCost adjust adjusted)
variable (R : FiniteRow)

def premium (f : ℕ → ℝ) (z : ℝ) (n : ℕ) :=
  1+Real.sqrt (excess (adjust f z) n)

lemma stretch (a b : ℕ) (h : 0 ≤ z) (p : m ≤ n) (t : ℝ) :
    z^m * raw R (a+m) b t ≤ premium R.sums z n * raw R a b t := by
  simp only [raw,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper_power R h p i)
    (ThermalBound.term_pos R a b t i j))
  simp only [pow_add,mul_pow]
  exact le_of_eq (by ring)

lemma forward_row (a b : ℕ) (h : 0 ≤ z) (p : m ≤ n) (t s : ℝ) :
    z^m * (R.sums (a+m+b+6) * raw R (a+m) b s - mean R (a+m+b+4) s ^ 2) ≤
    R.sums (a+m+b+6) * (premium R.sums z n * raw R a b t) := by
  rw [ThermalBound.invariant_raw R _ _ s t]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (pow_nonneg h _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (stretch R a b h p t) (ThermalBound.mass_pos _ _)

def readPremium (D : Slab.Data) (z : ℝ) (n : ℕ) :=
  1+Real.sqrt (z^(n+n+n+3)*D.1 (n+n+n+2)-2*(z^(n+n+2)*D.1 (n+n+1))+z^(n+1)*D.1 n)

lemma cost_eq (f : ℕ → ℝ) (d : Slab.Readings) (z : ℝ) (n : ℕ) :
    readPremium (Slab.sample f d) z n = premium f z (n+1) := by
  simp only [readPremium,premium,excess,adjust,Slab.sample,
    show n+1+(n+1) = n+n+2 by omega,show n+n+2+(n+1)=n+n+n+3 by omega]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSymmetric -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

open Slab (FiniteRow)
open ThermalBound (raw mean term read startCost adjust adjusted)
variable (R : FiniteRow)

open ThermalBound (shift locations)
open Orbit (patch_valid sums)
variable (B : Orbit.Frame)

theorem forward_closed (a b : ℕ) (h : 0 ≤ z) (p : m ≤ n+1) (t s : ℝ) {c : ℝ} {D : Slab.Data}
    (u : D ∈ Slab.admissible c) :
    z^m * startCost D a b m s ≤ D.1 (a+m+b+5)*(readPremium D z n * ThermalBound.read D a b t) := by
  let S : Set Slab.Data :=
    {D | z^m * startCost D a b m s ≤ D.1 (a+m+b+5)*(readPremium D z n * ThermalBound.read D a b t)}
  have v : IsClosed S := by
    apply isClosed_le
    · unfold startCost ThermalBound.read;fun_prop
    unfold readPremium ThermalBound.read;fun_prop
  suffices k : Slab.models c ⊆ S from closure_minimal k v u
  rintro D ⟨⟨A,_⟩,rfl⟩
  simp only [S,Set.mem_setOf_eq,startCost,Slab.rowData,cost_eq]
  simp only [Slab.sample,ThermalBound.read,ThermalBound.compute_trace,ThermalBound.single_mean]
  exact forward_row A a b h p t s

theorem forward_station (l : ℕ) (i : Axis) (w : Mesh 1) (a b : ℕ)
    (h : 0 ≤ z) (p : m ≤ n+1) (t : ℝ) :
    z^m * ThermalBound.read (Orbit.patch B l i w).data (a+m) b (ThermalBound.shift B l i (a+m+b+6) w) ≤
    premium (Orbit.patch B l i w).sumZ z (n+1) * ThermalBound.read (Orbit.patch B l i w).data a b t := by
  let u := a+m+b+6
  have d : 0 < (Orbit.patch B l i w).sumZ u := by
    rw [Orbit.scaled_sum B l i w (show 0 < u by unfold u;omega)];exact Real.exp_pos _
  have y := ThermalBound.mean_zero B l i w (a+m+b+3)
  have v := forward_closed a b h p t (ThermalBound.shift B l i u w)
    ((Orbit.patch B l i w).exact_model (patch_valid B l i w) (lt_add_one _))
  change (Orbit.patch B l i w).data.2 0 _ (ThermalBound.shift B l i u w) = 0 at y
  have q : readPremium (Orbit.patch B l i w).data z n = premium (Orbit.patch B l i w).sumZ z (n+1) :=
    cost_eq _ _ _ _
  rw [startCost,y,zero_pow (by decide : 2 ≠ 0),sub_zero,q,mul_left_comm] at v
  exact le_of_mul_le_mul_left v d

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeFuture -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal

open Slab (FiniteRow)
open ThermalBound (raw mean term read startCost adjust adjusted)
variable (R : FiniteRow)

open ThermalBound (shift locations)
open Orbit (patch_valid sums)
variable (B : Orbit.Frame)

lemma premium_limit (f : Replicas.Profile l P) (i : Axis) (h : 0 < n) (z : ℝ) :
    Tendsto (fun w => premium (Orbit.patch B l i w).sumZ z n) fine
      (𝓝 (premium (sums B P) z n)) := by
  have t (k) (p : 0 < k) := (Orbit.trace_limit B (j:=i) f shrinks p).const_mul (z^k)
  exact ((((t (n+n+n) (by omega)).sub ((t (n+n) (by omega)).const_mul 2)).add
    (t n h)).sqrt).const_add 1

lemma forward_pair (f : Replicas.Profile l P) (g : RealizesPair l (diag i) Y)
    (a b : ℕ) (h : 0 ≤ z) (p : m ≤ n) (y : 0 < n) :
    z^m * (sums B P (a+m+b+6) * (Y (locations B (a+m) b)).re) ≤
    premium (sums B P) z n * (sums B P (a+b+6) * (Y (locations B a b)).re) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero y.ne'
  haveI := fine_live
  have l₁ := (ThermalBound.pair_limit B (a:=a+m) (b:=b) shrinks f g rfl).const_mul (z^m)
  have l₂ := (premium_limit B f i (by omega : 0 < r+1) z).mul
    (ThermalBound.pair_limit B (a:=a) (b:=b) shrinks f g rfl)
  exact le_of_tendsto_of_tendsto l₁ l₂ (Eventually.of_forall fun w =>
    forward_station B l i w a b h p (ThermalBound.shift B l i (a+b+6) w))

theorem forward (f : Replicas.Profile l P) (g : RealizesPair l (diag i) Y)
    (z : ℝ) (h : a+b+6 = n) (p : m ≤ n) :
    adjusted B P z (n+m) * (Y (locations B (a+m) b)).re ≤
    (1+Real.sqrt (excess (adjusted B P z) n)) *
      (adjusted B P z n * (Y (locations B a b)).re) := by
  let u := exp (-z*(B.t*B.x*B.y))
  have d : 0 < u := exp_pos _
  have w := mul_le_mul_of_nonneg_left (forward_pair B f g a b d.le p (by omega)) (pow_nonneg d.le n)
  rw [show a+m+b+6=n+m by omega,h,premium] at w
  rw [ThermalBound.change_bulk]
  simp only [u,adjust,pow_add] at w ⊢
  refine le_trans ?_ (w.trans ?_)
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeIncrease -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

lemma growth {D ε X Y F L B A : ℝ} (g : 1 ≤ D) (s : ε ≤ D/2)
    (p : |X-D| ≤ ε) (q : |Y-D| ≤ ε) (v : F ≤ 4*ε)
    (a : 0 ≤ A) (b : 0 ≤ B) (w : Y*L ≤ (1+√F)*(X*(B+A))) :
    1+L ≤ exp ((4*ε+2*√ε)+A) * (1+B) := by
  rw [abs_le] at p q
  have h : 0 ≤ ε := by linarith
  have t : 1/2 ≤ Y := by linarith
  have y : 0 < Y := by linarith
  have k : X ≤ Y*exp (4*ε) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) y.le)
    nlinarith
  have d : 1+√F ≤ exp (2*√ε) := by
    refine le_trans ?_ (add_one_le_exp _)
    have z := Real.sqrt_le_sqrt v
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at z
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at z
    linarith
  have r : L ≤ exp (4*ε+2*√ε)*(B+A) := by
    apply le_of_mul_le_mul_left _ y
    refine w.trans ?_
    rw [exp_add]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (add_nonneg b a))
      (by positivity : 0 ≤ 1+√F))
    exact (mul_le_mul_of_nonneg_right d (by positivity)).trans_eq (by ring)
  have z : 1 ≤ exp (4*ε+2*√ε) := le_trans (le_add_of_nonneg_left (by positivity)) (add_one_le_exp _)
  rw [exp_add (4*ε+2*√ε)]
  apply le_trans (add_le_add z r)
  have c : 1+(B+A) ≤ exp A*(1+B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
    nlinarith
  rw [mul_assoc (exp (4*ε+2*√ε)) (exp A)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left c (exp_pos _).le)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeLength -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

def amount (r : ℕ) (μ : ℝ) (n : ℕ) := 4*small r μ n + 2*√(small r μ n)

lemma summable_amount (r : ℕ) (v : 0 < μ) : Summable (amount r μ) := by
  have h : exp (-(μ/4)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have y := summable_geometric_of_lt_one (exp_pos _).le h
  have q : exp (-(μ/2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have z := summable_geometric_of_lt_one (exp_pos _).le q
  refine ((z.mul_left (4*pref r)).add (y.mul_left (2*√(pref r)))).congr fun n => ?_
  simp only [amount,small,← exp_nat_mul]
  have iden (x : ℝ) : √(exp x) = exp (x/2) := by
    rw [← Real.sqrt_sq (exp_pos (x/2)).le,sq,← exp_add,add_halves]
  rw [Real.sqrt_mul (LimitRank.pref_pos _).le,iden,
    show (n:ℝ)* -(μ/2) = -μ*(n/2:ℝ) by ring,
    show (n:ℝ)* -(μ/4) = -μ*(n/2:ℝ)/2 by ring]
  ring

def Good (z : ℝ) (P : Period → ℝ) (r : ℕ) (μ : ℝ) (n : ℕ) :=
  small r μ n ≤ (r:ℝ)/2 ∧
  ∀ j, ThermalBound.steps n ≤ j → j ≤ 3*ThermalBound.steps n →
    |adjusted (box (n+1)) P z j - r| ≤ small r μ n

theorem good (g : Fast (Stress.rect P) z r (pref r) μ) (v : 0 < μ) (p : 0 < r) :
    ∀ᶠ n in atTop, Good z P r μ n := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(μ/2) < 0))).const_mul (pref r))
  rw [mul_zero] at y
  have w : Tendsto (small r μ) atTop (𝓝 0) := y.congr fun n => by
    rw [small,← exp_nat_mul];congr 2;ring
  have k : (1:ℝ) ≤ r := by exact_mod_cast p
  filter_upwards [h.eventually (g 20),w.eventually
    (gt_mem_nhds (by linarith : 0 < (r:ℝ)/2)),eventually_ge_atTop 12] with n u t b
  refine ⟨t.le,fun j q f => ?_⟩
  have l : 2*CircleCubes.half (n+1) ∈ Set.Icc ((n:ℝ)/2) (20*((n:ℝ)/2)) := by
    rw [← length_width]
    have a := (geometry b).2.1
    exact in_band a.1 (a.2.trans (by omega))
  have t₀ : (12:ℝ) ≤ n := by exact_mod_cast b
  have t₁ : (18:ℝ)*(n+6) ≤ j := by unfold ThermalBound.steps at q;exact_mod_cast q
  have t₂ : (j:ℝ) ≤ 3*(18*(n+6)) := by unfold ThermalBound.steps at f;exact_mod_cast f
  exact u ((j:ℝ)*(1/9)) ⟨by linarith,by linarith⟩ _ l _ l

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeBound -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

def start (n j : ℕ) := ThermalBound.steps n - (9*j+6)
def wide (Y : Samples 2 → ℂ) (n j : ℕ) :=
  (Y (locations (box (n+1)) (start n j) (9*j))).re

lemma enough (h : j ≤ n) : start n j + 9*j + 6 = ThermalBound.steps n := by unfold start ThermalBound.steps;omega

theorem wide_limit (g : RealizesPair l (diag i) Y) (p : j ≤ n) :
    Tendsto (fun w => (record l (3*j+1) (width (n+1)) (width (n+1)) (width n) i 2 w).re)
      fine (𝓝 (wide Y n j)) := by
  have e := enough p
  exact record_limit g (by unfold width ThermalBound.steps at *;omega) (by omega) (n+1)

theorem improve (f : Replicas.Profile l P) (g : RealizesPair l (diag i) Y)
    (p : j ≤ n) (v : 0 < r) (b : Good z P r μ n)
    (x : 0 ≤ H) (w : wide Y n j ≤ row (diag i) Y n j + H) :
    1+row (diag i) Y (n+1) j ≤ exp (amount r μ n + H) * (1+row (diag i) Y n j) := by
  have a := forward (box (n+1)) f g z (enough p) (by unfold ThermalBound.steps;omega : 18 ≤ ThermalBound.steps n)
  have d := enough p
  have y : start n j + 18 + 9*j + 6 = ThermalBound.steps (n+1) := by unfold ThermalBound.steps at *;omega
  rw [ThermalBound.cube_value (i:=i) y rfl] at a
  have u := b.2 (ThermalBound.steps n) le_rfl (by omega)
  have c := b.2 (ThermalBound.steps n+18) (by omega) (by unfold ThermalBound.steps;omega)
  have t : 0 < (r:ℝ) := Nat.cast_pos.mpr v
  have b₀ : 0 ≤ adjusted (box (n+1)) P z (ThermalBound.steps n) := (exp_pos _).le
  have m := mul_le_mul_of_nonneg_left w b₀
  have s : 0 ≤ row (diag i) Y n j := (g.positive (TimeDifferences.room
    (show j ≤ n+2 by omega))).1
  refine growth (by exact_mod_cast v) b.1 u c ?_ x s
    (a.trans (mul_le_mul_of_nonneg_left m (by positivity)))
  have q := b.2 (ThermalBound.steps n+ThermalBound.steps n) (by omega) (by omega)
  have e := b.2 (ThermalBound.steps n+ThermalBound.steps n+ThermalBound.steps n) (by omega) (by omega)
  unfold excess
  rw [abs_le] at u q e
  linarith only [u,q,e]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCauchy -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

theorem one_sided {F U : ℕ → ℝ} (h : Summable U)
    (p : ∀ᶠ n in atTop, 0 ≤ F n ∧ 1+F (n+1) ≤ exp (U n) * (1+F n)) :
    ∃ L, Tendsto F atTop (𝓝 L) := by
  let s := fun n => ∑ j ∈ range n, U j
  let W := fun n => exp (-(s n)) * (1+F n)
  obtain ⟨N,v⟩ := eventually_atTop.1 p
  have m : Antitone (fun n => W (n+N)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    change W (n+1+N) ≤ W (n+N)
    rw [show n+1+N = n+N+1 by omega]
    unfold W
    refine (mul_le_mul_of_nonneg_left (v (n+N) (by omega)).2 (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← exp_add]
    congr 2
    rw [show s (n+N+1) = s (n+N)+U (n+N) from sum_range_succ U _]
    ring
  have b : BddBelow (Set.range fun n => W (n+N)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    have := (v (n+N) (by omega)).1
    unfold W;positivity
  have q : Tendsto W atTop (𝓝 _) := (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf m b)
  have a : Tendsto s atTop (𝓝 (∑' j, U j)) := h.hasSum.tendsto_sum_nat
  refine ⟨_,(((a.rexp).mul q).sub_const 1).congr fun n => ?_⟩
  simp only [W,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul,add_sub_cancel_left]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCross -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

def CrossControl (l k : ℕ) (μ C : ℝ) :=
  0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c, band n a → band n b → band n c →
    ∀ i e, e ≠ 2 → ∀ᶠ w in fine, sampleCost l k a b c i e w ≤ C*exp (μ*((n:ℝ)/4))

def Transverse (l k : ℕ) := ∀ μ : ℝ, 0 < μ → ∃ C, CrossControl l k μ C

def CrossStep (l k n : ℕ) (B : ℝ) :=
  ∀ a b c d, band n a → band n b → band n c → band n d → c ≤ d →
    ∀ i e, e ≠ 2 → ∀ᶠ w in fine, ‖record l k a b d i e w - record l k a b c i e w‖ ≤ B

theorem sideways (f : Replicas.Profile l P) (g : Fast (Stress.rect P) z r (pref r) μ)
    (v : 0 < μ) (p : 0 < r) (b₀ : CrossControl l k μ C) :
    ∃ E : ℕ → ℝ, Summable E ∧ ∀ᶠ n in atTop, CrossStep l k n (E n) := by
  obtain ⟨x,h⟩ := b₀
  refine ⟨_,series C r v,?_⟩
  filter_upwards [h,cheap g v p,eventually_ge_atTop (k+4)] with n t u w
  intro a b c d A B D H q i e e₀
  have y := u a b c d A B D H q
  have j := price_limit (a:=a) (b:=b) f (by have := A.1;omega) (by have := B.1;omega)
    (by have := D.1;omega) q
  have z : 0 < small r μ n := mul_pos (LimitRank.pref_pos _) (exp_pos _)
  have m := j.abs.eventually (gt_mem_nhds (show |priceAt P a b c d| < 32*small r μ n by linarith))
  filter_upwards [t a b c A B D i e e₀,m] with W a₁ a₂
  refine (lengthen (w.trans D.1) q l a b i e W).trans (fee_mono ?_)
  rw [← join]
  exact mul_le_mul a₁ a₂.le (abs_nonneg _) (by positivity)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeAcross -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

lemma transverse_change (t : CrossStep l k n H) (A : band n a) (B : band n b)
    (J : band n d) (h : a ≤ d) (i : Axis) :
    ∀ᶠ w in fine, ‖record l k d d b i 2 w - record l k a a b i 2 w‖ ≤ 2*|H| := by
  obtain ⟨x,rfl⟩ := cyc.surjective i
  obtain ⟨y,rfl⟩ := cyc.surjective x
  filter_upwards [t a b a d A B A J h (cyc y) 1 (by decide),
    t b d a d B J A J h y 0 (by decide)] with w u v
  rw [turn l k d a b,turn l k a a b] at u
  rw [turn l k d b d,turn l k a b d,turn l k d d b,turn l k d a b] at v
  change ‖record l k d a b (cyc (cyc y)) 2 w - record l k a a b (cyc (cyc y)) 2 w‖ ≤ H at u
  change ‖record l k d d b (cyc (cyc y)) 2 w - record l k d a b (cyc (cyc y)) 2 w‖ ≤ H at v
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add v u).trans (by linarith only [le_abs_self H]))

lemma across (g : RealizesPair l (diag i) Y) (h : j ≤ n) (p : 12 ≤ n)
    (t : CrossStep l (3*j+1) n H) :
    wide Y n j ≤ row (diag i) Y n j + 2*|H| := by
  obtain ⟨A,B,r,_⟩ := geometry p
  have w := dist_pass (cube_limit g h) (wide_limit g h) (transverse_change t A A B r i)
  rw [Real.dist_eq,abs_le] at w
  linarith only [w.1]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeMonotone -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

theorem transverse_converges (g : RealizesPair l (diag i) Y)
    (f : Replicas.Profile l P) (a : Fast (Stress.rect P) z r (pref r) μ)
    (v : 0 < μ) (p : 0 < r) {E : ℕ → ℝ} (s : Summable E)
    (t : ∀ᶠ n in atTop, CrossStep l (3*j+1) n (E n)) :
    ∃ L : ℝ, Tendsto (fun n => row (diag i) Y n j) atTop (𝓝 L) := by
  refine one_sided ((summable_amount r v).add (s.abs.mul_left 2)) ?_
  filter_upwards [t,good a v p,eventually_ge_atTop j,eventually_ge_atTop 12] with n y b d r₀
  exact ⟨(g.positive (TimeDifferences.room (show j ≤ n+2 by omega))).1,
    improve f g d p b (by positivity) (across g d r₀ y)⟩

def earlier (n : ℕ) := n-1-probeTime n

lemma earlier_grows : Tendsto earlier atTop atTop :=
  tendsto_atTop.mpr fun j => (eventually_ge_atTop (2*(j+1))).mono fun n y => by
    unfold earlier probeTime;omega

theorem transverse_early (g : RealizesPair l (diag i) Y)
    (h : 12 ≤ n) (t : CrossStep l 1 n H) :
    dist (row (diag i) Y (earlier n) 0) (ThermalBound.early Y n (probeTime n)) ≤ 2*|H| := by
  obtain ⟨A,_,_,D,r⟩ := geometry h
  have w := cube_limit g (Nat.zero_le (earlier n))
  have e : width (earlier n) = shorter n := by unfold width earlier shorter probeTime;omega
  rw [e] at w
  exact dist_pass w (early_limit g n) (transverse_change t D D A r i)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSpatial -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open ThermalBound (adjusted locations steps box)

def AllCross (l : ℕ) := ∀ j, Transverse l (3*j+1)

theorem spatial_values (g : RealizesPair l (diag i) Y) (h : Scalar l r) (b : AllCross l) :
    EarlyBound Y ∧ ∃ F, CircleCubes.Values (diag i) Y F := by
  obtain ⟨P,z,d,μ,f,v,_,u,p⟩ := h
  have t (j : ℕ) := sideways f p u v ((b j μ u).choose_spec)
  choose E s c using t
  choose F y using fun j => transverse_converges g f p u v (s j) (c j)
  refine ⟨?_,F,fun j _ => y j⟩
  have m := (y 0).comp earlier_grows
  have e : Tendsto (fun n => ThermalBound.early Y n (probeTime n)) atTop (𝓝 (F 0)) := by
    apply m.congr_dist
    have a := (s 0).abs.tendsto_atTop_zero.const_mul 2
    rw [mul_zero] at a
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ a
    filter_upwards [c 0,eventually_ge_atTop 12] with n k h
    exact transverse_early g h k
  exact ⟨|F 0|+1,(e.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ x => x.le⟩

theorem from_cross (h : Scalar l r) (b : AllCross l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ := by
  obtain ⟨μ,u,c⟩ := ThermalBound.uniform_gap h
  refine ⟨μ,u,fun i Y a => ?_⟩
  obtain ⟨t,y⟩ := spatial_values a h b
  have d := c i Y a t
  obtain ⟨ν,g,w,q⟩ := (ThermalBound.full_iff a d).mpr y
  exact ⟨d,ν,g,w,q,ThermalBound.signal_limit g⟩

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeBar -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

def bar (u β : ℝ) (l : ℕ) (i : Axis) (x y v : Site N) :=
  (expectation β l (fun U =>
    (localQ u β l (diag i) (x+v) U * localQ u β l (diag i) (y+v) U) *
    (localQ u β l (diag i) x U * localQ u β l (diag i) y U))).re

def panel (u β : ℝ) (l : ℕ) (i e f : Axis) (k t : ℕ) (N : Shape) :=
  bar u β l i (site N f t) (-site N f (t+1)) (site N e k)

lemma on_time (N : Shape) (t : ℕ) :
    reflectSite (site N 2 t) = -site N 2 (t+1) := by
  funext d
  by_cases h : d = 2
  · subst d; simp [reflectSite,rev,mirror,site];abel
  simp [reflectSite,rev,mirror,site,h]

lemma pushed (N : Shape) (p : e ≠ 2) (k t : ℕ) :
    reflectSite (pushSite N e k t) = -site N 2 (t+1) + site N e k := by
  rw [← on_time]
  funext d
  by_cases h : d = 2
  · subst d; simp [pushSite,reflectSite,rev,mirror,site,Ne.symm p]
  simp [pushSite,reflectSite,rev,mirror,h,add_comm]

lemma square_eq (h : margin r 2 x) (g : margin r 2 y) (u β : ℝ) (l : ℕ) (i : Axis) :
    square (N:=rect a b r r) (LengthChange.count a b r r) β l (patch u β l i x y) =
    (expectation β l (fun U => (localQ u β l (diag i) x U *
      localQ u β l (diag i) (reflectSite x) U) *
      (localQ u β l (diag i) y U * localQ u β l (diag i) (reflectSite y) U))).re := by
  unfold square
  refine congrArg Complex.re (congrArg (expectation _ _) (funext fun U => ?_))
  have z : parity 2 (Cyclic.diag i) = 1 := by simp [parity,Cyclic.diag]
  simp only [patch,test,← patch_reflection (LengthChange.count a b r r),
    local_patch (LengthChange.count a b r r) _ _ _ _ x h,
    local_patch (LengthChange.count a b r r) _ _ _ _ y g,
    map_mul,local_reflected,z,one_mul,local_real]
  ring

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeFaces -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma single_shift {x y : Site N} (u β : ℝ) (l : ℕ) (i : Axis) (v : Site N) :
    pair u β l i (x+v) (y+v) = pair u β l i x y := by
  let g := fun U => localQ u β l (diag i) x U * localQ u β l (diag i) y U
  have c : Continuous g := (local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _)
  have h := same_expectation (slide_law v) (fun U => density_slide _ U β l) g c
  simp only [g,ThermalBound.local_slide] at h
  exact h.symm

def edge (u β : ℝ) (l : ℕ) (i : Axis) (t : ℕ) (N : Shape) :=
  (pair u β l i (site N 2 t) (-site N 2 (t+1))).re

lemma faces (u β : ℝ) (l a b : ℕ) (i : Axis) (p : e ≠ 2)
    {k t : ℕ} (v : 2 ≤ t) (w : k+t+2 < r) :
    mirrors u β l a b r i e k t =
    max |edge u β l i t (rect a b r r)| |panel u β l i e 2 k t (rect a b r r)| := by
  have h := fits (a:=a) (b:=b) v w e
  have y := fits (a:=a) (b:=b) v (by omega : 0+t+2 < r) e
  rw [flat] at y
  have z : parity 2 (Cyclic.diag i) = 1 := by simp [parity,Cyclic.diag]
  rw [mirrors,cost,square_eq h y,LengthChange.reflected]
  simp only [z,one_mul,pushed _ p,on_time]
  have f (N : Shape) : pushSite N e k t = site N 2 t + site N e k := add_comm _ _
  simp only [f]
  rw [edge,← single_shift (v:=site (rect a b r r) e k)]
  rfl

lemma cycle_minus (N : Shape) (e : Axis) (k : ℕ) :
    Rigid.turn cyc N (-site (N ∘ cyc) e k) = -site N (cyc e) k := by
  rw [← cycle_point]
  funext j
  obtain ⟨d,rfl⟩ := cyc.surjective j
  rw [look,Pi.neg_apply,Pi.neg_apply,look]
  rfl

lemma cycle_add (N : Shape) (x y : Site (N ∘ cyc)) :
    Rigid.turn cyc N (x+y) = Rigid.turn cyc N x + Rigid.turn cyc N y := by
  funext j
  obtain ⟨d,rfl⟩ := cyc.surjective j
  rw [look,Pi.add_apply,Pi.add_apply,look,look]
  rfl

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeDirection -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma turn_bar (N : Shape) (x y v : Site (N ∘ cyc)) (i : Axis) (u β : ℝ) (l : ℕ) :
    bar u β l i x y v =
    bar u β l (cyc i) (Rigid.turn cyc N x) (Rigid.turn cyc N y) (Rigid.turn cyc N v) := by
  let f := fun U => (localQ u β l (diag i) (x+v) U * localQ u β l (diag i) (y+v) U) *
    (localQ u β l (diag i) x U * localQ u β l (diag i) y U)
  have c : Continuous f :=
    ((local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _)).mul
      ((local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _))
  have h := same_expectation (axis_law cyc) (fun U => density_cycle U β l) f c
  simp only [f,clover_turn,cycle_add] at h
  exact congrArg Complex.re h

lemma turn_panel (N : Shape) (i e f : Axis) (k t : ℕ) (u β : ℝ) (l : ℕ) :
    panel u β l i e f k t (N ∘ cyc) =
      panel u β l (cyc i) (cyc e) (cyc f) k t N := by
  unfold panel
  rw [turn_bar,cycle_point,cycle_minus,cycle_point]

def path (q : Mesh 1) (i : Axis) (x : Fin 2 → Site q.sides) : SlowModes.Path 2 where
  grid := q
  labels := fun _ => diag i
  sites := later x 7
  origin := 0
  stride := 1

lemma slide_twice (x : Fin 2 → Site N) (a b : ℤ) :
    later (later x a) b = later x (a+b) := Shell.later_shift _ _ _

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeSlice -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma flat_time {x : Fin 2 → Site N} (s : Midpoint.Slice x 0) (j : Fin 2) (t : ℤ) :
    later x t j 2 = (t:ZMod (N 2).val) := by
  simp [later,clockStep,s j]

lemma center_path {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0)
    (h : (q.sides 2).val = 2*(n+15)) (i : Axis) :
    Midpoint.Centered (path q i x) n := by
  refine ⟨7,fun j => flat_time s j 7,?_⟩
  change 2*(2*(0:ℤ) + ↑(1*n:ℕ) + (2*7+1)) = ↑(q.sides 2).val
  rw [Nat.one_mul]
  omega

lemma covers_path {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0)
    (h : (q.sides 2).val = 2*(n+15)) (i : Axis) :
    SlowModes.covers (path q i x) (n+1) := by
  let b := (n+2)/2
  let w := (n+3)/2
  refine ⟨n+13,b,w,?_,?_,?_,?_⟩
  · change (q.sides 2).val = Plane.gap _ _
    unfold Plane.gap Plane.panelWidth;omega
  · intro t y z j
    change margin (n+13) 2 (later (later x 7) t j)
    rw [margin,slide_twice,flat_time s]
    unfold b w at y z
    have e : ((7+t).toNat:ℤ) = 7+t := Int.toNat_of_nonneg (by omega)
    rw [← e,Int.cast_natCast,ZMod.val_natCast_of_lt (by omega : (7+t).toNat < (q.sides 2).val)]
    omega
  · change (b:ℤ)-w ≤ 0
    unfold b w;omega
  change 0 + (↑(1*(n+1):ℕ):ℤ) + 1 ≤ b+w
  rw [Nat.one_mul];unfold b w;omega

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeMeasuring -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma as_clock (N : Shape) (k : ℕ) : clockStep N k = site N 2 k := by
  funext j
  by_cases e : j = 2
  · subst j;simp [clockStep,site]
  simp [clockStep,site,e]

lemma reading_bar {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0) (j l : ℕ) (i : Axis) :
    (SlowModes.readings l (path q i x) j).re =
      bar q.a (beta 1 q.a) l i (x 0) (x 1) (site q.sides 2 (j+15)) := by
  let p := fun _ : Fin 2 => diag i
  have y : signs p = 1 := by simp [signs,p,parity,Cyclic.diag]
  change (crossed q.a (beta 1 q.a) l p (later (later x 7) (2*0+↑(1*j:ℕ))) p (later x 7)).re = _
  rw [slide_twice,Shell.cross_move _ _ _ _ _ _ _ _ _ 8,
    show (7:ℤ)+(2*0+↑(1*j:ℕ))+8 = ↑(j+15:ℕ) by rw [Nat.one_mul];omega,crossed,
    Midpoint.reflected s,show -(2*(0:ℤ)+1)-(7-8) = 0 by norm_num,Midpoint.unshifted,y]
  simp only [word,Fin.prod_univ_two,later,as_clock,one_mul]
  rfl

lemma slide_bound {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0)
    (h : (q.sides 2).val = 2*n) (i : Axis) (l : ℕ)
    (a : 15 ≤ j) (b : j ≤ k) (c : k ≤ n) :
    |bar q.a (beta 1 q.a) l i (x 0) (x 1) (site q.sides 2 k)| ≤
      |bar q.a (beta 1 q.a) l i (x 0) (x 1) (site q.sides 2 j)| := by
  have d : (q.sides 2).val = 2*(n-15+15) := by omega
  have z := covers_path s d i
  have y := Midpoint.decreasing_to_center (center_path s d i) z l
    (by omega : j-15 ≤ k-15) (by omega)
  obtain ⟨V,e⟩ := SlowModes.path_measurement l z
  have u : 0 ≤ (SlowModes.readings l (path q i x) (k-15)).re := by
    rw [e _ (by omega),Complex.ofReal_re]
    exact sum_nonneg fun i _ => mul_nonneg (V.charge i) (pow_nonneg (V.positive i) _)
  rw [reading_bar s,show k-15+15 = k by omega] at u
  rw [abs_of_nonneg u]
  rw [reading_bar s,reading_bar s,show k-15+15 = k by omega,show j-15+15 = j by omega] at y
  exact y.trans (le_abs_self _)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeNarrow -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma panel_down (h : (q.sides 2).val = 2*n) (i : Axis) (l t : ℕ) (p : f ≠ 2)
    (a : 15 ≤ j) (b : j ≤ k) (c : k ≤ n) :
    |panel q.a (beta 1 q.a) l i 2 f k t q.sides| ≤
      |panel q.a (beta 1 q.a) l i 2 f j t q.sides| := by
  let x := ![site q.sides f t,-site q.sides f (t+1)]
  have s : Midpoint.Slice x 0 := by
    intro j
    fin_cases j <;> simp [x,site,Ne.symm p]
  exact slide_bound s h i l a b c

def Down (q : Mesh 1) (e : Axis) (n : ℕ) :=
  ∀ (i f : Axis) (l t j k : ℕ), f ≠ e → 15 ≤ j → j ≤ k → k ≤ n →
    |panel q.a (beta 1 q.a) l i e f k t q.sides| ≤
      |panel q.a (beta 1 q.a) l i e f j t q.sides|

lemma rotate_down (e : Axis) (g : Down (permuteMesh q) e n) : Down q (cyc e) n := by
  intro i f l t j k p a b c
  obtain ⟨u,rfl⟩ := cyc.surjective i
  obtain ⟨v,rfl⟩ := cyc.surjective f
  rw [← turn_panel,← turn_panel]
  exact g u v l t j k (by intro h;exact p (congrArg cyc h)) a b c

lemma direction (q : Mesh 1) (e : Axis) (h : (q.sides e).val = 2*n) : Down q e n := by
  have z (w : Mesh 1) (t : (w.sides 2).val = 2*n) : Down w 2 n :=
    fun i f l u _ _ p => panel_down t i l u p
  fin_cases e
  · exact rotate_down 2 (z (permuteMesh q) h)
  · exact rotate_down (cyc 2) (rotate_down 2 (z (permuteMesh (permuteMesh q)) h))
  exact z q h

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeConstant -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

set_option maxHeartbeats 600000 in
lemma vacuum_square {x : Fin 2 → Site N} (p : Fin 2 → Label)
    (h : (N 2).val = r+1+r+1) (z : Shell.insideCut r x)
    (u : ℝ) (v : 0 ≤ β) (l : ℕ) :
    ‖expectation β l (word u β l p x)‖^2 ≤ (crossed u β l p x p x).re := by
  let F := fun (b : Bool) (U : Field N) => if b then word u β l p x U else 1
  let D := fun (b : Bool) (U : Field N) =>
    if b then signs p * word u β l p (reflectSite ∘ x) U else 1
  have a (b) : Continuous (F b) := by
    cases b
    · exact continuous_const
    exact word_cont _ _ _ _ _
  have c (b) : Continuous (D b) := by
    cases b
    · exact continuous_const
    exact continuous_const.mul (word_cont _ _ _ _ _)
  have y (b U) : F b (LinkRP.fill (Torus.Bridge.Plane.early h U)) = F b U := by
    cases b
    · simp only [F,Bool.false_eq_true,if_false]
    simp only [F,if_true,word]
    refine prod_congr rfl fun j _ => ?_
    exact local_patch h u β (l:ℤ) (p j) (x j) (z j) U
  have t (b U) : conj (F b (reflectField U)) = D b U := by
    cases b
    · simp [D,F]
    exact word_star u β (l:ℤ) p x U
  have e := schwarz (link_form h v l F D a c y t) true false
  have w : expectation β l (fun _ : Field N => 1) = 1 := by
    simp only [expectation,mul_one]
    exact div_self (LengthChange.nz v l N)
  simp only [F,D,if_true,Bool.false_eq_true,if_false,mul_one,w,Complex.one_re] at e
  exact e

lemma edge_translate (q : Mesh 1) (i : Axis) (l : ℕ) (x : Fin 2 → Site q.sides) (b : ℤ) :
    expectation (beta 1 q.a) l (word q.a (beta 1 q.a) l (fun _ => diag i) (later x b)) =
      pair q.a (beta 1 q.a) l i (x 0) (x 1) := by
  unfold word
  simp only [Fin.prod_univ_two,later]
  exact single_shift _ _ _ _ _

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeProjection -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma diagonal_bar {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0) (j l : ℕ) (i : Axis) :
    (crossed q.a (beta 1 q.a) l (fun _ => diag i) (later x (7+j))
      (fun _ => diag i) (later x (7+j))).re =
      bar q.a (beta 1 q.a) l i (x 0) (x 1) (site q.sides 2 (2*j+15)) := by
  have y : signs (fun _ : Fin 2 => diag i) = 1 := by simp [signs,parity,Cyclic.diag]
  rw [Shell.cross_move _ _ _ _ _ _ _ _ _ (8+j),
    show (7:ℤ)+j+(8+j) = ↑(2*j+15:ℕ) by omega,crossed,
    Midpoint.reflected s,show -(2*(0:ℤ)+1)-(7+j-(8+j)) = 0 by omega,Midpoint.unshifted,y]
  simp only [word,Fin.prod_univ_two,later,as_clock,one_mul]
  rfl

lemma projected {x : Fin 2 → Site q.sides} (s : Midpoint.Slice x 0)
    (h : (q.sides 2).val = 2*n) (i : Axis) (l : ℕ) (a : 15 ≤ j) (b : 3*j ≤ n) :
    ‖pair q.a (beta 1 q.a) l i (x 0) (x 1)‖^2 ≤
      |bar q.a (beta 1 q.a) l i (x 0) (x 1) (site q.sides 2 j)| := by
  have d : (q.sides 2).val = n-1+1+(n-1)+1 := by omega
  have v : Shell.insideCut (n-1) (later x (7+j)) := by
    intro k
    rw [margin,flat_time s,show (7:ℤ)+j = ((7+j:ℕ):ℤ) by omega,Int.cast_natCast,
      ZMod.val_natCast_of_lt (by omega : 7+j < (q.sides 2).val)]
    omega
  have g : 0 ≤ beta 1 q.a := by have := q.pos;unfold beta;positivity
  have y := vacuum_square (fun _ => diag i) d v q.a g l
  rw [edge_translate,diagonal_bar s] at y
  exact y.trans ((le_abs_self _).trans (slide_bound s h i l a (by omega) (by omega)))

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeBottom -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma turn_pair (N : Shape) (x y : Site (N ∘ cyc)) (i : Axis) (u β : ℝ) (l : ℕ) :
    pair u β l i x y =
    pair u β l (cyc i) (Rigid.turn cyc N x) (Rigid.turn cyc N y) := by
  let f := fun U => localQ u β l (diag i) x U * localQ u β l (diag i) y U
  have c : Continuous f := (local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _)
  have h := same_expectation (axis_law cyc) (fun U => density_cycle U β l) f c
  simp only [f,clover_turn] at h
  exact h

def Below (q : Mesh 1) (e : Axis) (n : ℕ) :=
  ∀ (i f : Axis) (l t j : ℕ), f ≠ e → 15 ≤ j → 3*j ≤ n →
    ‖pair q.a (beta 1 q.a) l i (site q.sides f t) (-site q.sides f (t+1))‖^2 ≤
      |panel q.a (beta 1 q.a) l i e f j t q.sides|

lemma project_time (q : Mesh 1) (h : (q.sides 2).val = 2*n) : Below q 2 n := by
  intro i f l t j p a b
  let x := ![site q.sides f t,-site q.sides f (t+1)]
  have s : Midpoint.Slice x 0 := by
    intro j
    fin_cases j <;> simp [x,site,Ne.symm p]
  exact projected s h i l a b

lemma turn_edge (N : Shape) (i f : Axis) (t l : ℕ) (u β : ℝ) :
    pair u β l i (site (N ∘ cyc) f t) (-site (N ∘ cyc) f (t+1)) =
    pair u β l (cyc i) (site N (cyc f) t) (-site N (cyc f) (t+1)) := by
  rw [turn_pair,cycle_point,cycle_minus]

lemma rotate_below (e : Axis) (g : Below (permuteMesh q) e n) : Below q (cyc e) n := by
  intro i f l t j p a b
  obtain ⟨u,rfl⟩ := cyc.surjective i
  obtain ⟨v,rfl⟩ := cyc.surjective f
  rw [← turn_panel,← turn_edge]
  exact g u v l t j (by intro h;exact p (congrArg cyc h)) a b

lemma below (q : Mesh 1) (e : Axis) (h : (q.sides e).val = 2*n) : Below q e n := by
  fin_cases e
  · exact rotate_below 2 (project_time (permuteMesh q) h)
  · exact rotate_below (cyc 2) (rotate_below 2 (project_time (permuteMesh (permuteMesh q)) h))
  exact project_time q h

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeScale -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

def rectangleValue (l a b c : ℕ) (i e : Axis) (w : Mesh 1) :=
  panel w.a (beta 1 w.a) l i e 2 (unit w) (unit w) (dim (full w c) (full w a) (full w b))

lemma enough_sites : ∀ᶠ w in fine, 15 ≤ unit w := by
  have h : Tendsto (fun w => w.a*(unit w:ℝ)) fine (𝓝 (1/3)) :=
    Orbit.ticks_limit shrinks (by norm_num)
  filter_upwards [shrinks.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/3))] with w v z
  by_contra! y
  have e : (unit w:ℝ) < 15 := by exact_mod_cast y
  nlinarith only [z,v,mul_lt_mul_of_pos_left e w.pos]

lemma lateral (p : 0 < a) (t : 0 < b) (h : 0 < c)
    (A : n ≤ a) (B : n ≤ b) (D : n ≤ c) (e : Axis) (w : Mesh 1) :
    ∃ m : ℕ, ((rectangle (arm h) (arm p) (arm t) w).sides e).val = 2*(unit w*m) ∧ n ≤ m := by
  have g (j : ℕ) (s : 0 < j) : (Chart.length (full w j)).val = 2*(unit w*j) :=
    (max_eq_right (show 1 ≤ full w j by have := full_big w j;omega)).trans (full_eq w s)
  fin_cases e
  · exact ⟨a,g _ p,A⟩
  · exact ⟨b,g _ t,B⟩
  exact ⟨c,g _ h,D⟩

lemma cap {x : ℂ} {y z : ℝ} (h : ‖x‖^2 ≤ |z|) (p : |y| ≤ |z|) :
    max |x.re| |y| ≤ 1+|z| := by
  apply max_le
  · refine (Complex.abs_re_le_norm x).trans ?_
    nlinarith [sq_nonneg (‖x‖-1)]
  exact p.trans (le_add_of_nonneg_left zero_le_one)

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeRectangle -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

theorem one_rectangle (A : band n a) (B : band n b) (D : band n c)
    (y : k+4 ≤ n) (h : 1 ≤ k) (t : e ≠ 2) (i : Axis) (l : ℕ) (w : Mesh 1)
    (q : 15 ≤ unit w) :
    sampleCost l k a b c i e w ≤ 1 + |rectangleValue l a b c i e w| := by
  have a₁ := A.1
  have b₁ := B.1
  have c₁ := D.1
  have p : 0 < a := by omega
  have z : 0 < b := by omega
  have v : 0 < c := by omega
  let M := rectangle (arm v) (arm p) (arm z) w
  obtain ⟨m,f,r⟩ := lateral p z v a₁ b₁ c₁ e w
  have u := below M e f i 2 l (unit w) (unit w) (Ne.symm t) q
    (by rw [mul_comm];exact Nat.mul_le_mul_left _ (by omega))
  have o := direction M e f i 2 l (unit w) (unit w) (unit w*k) (Ne.symm t)
    q (Nat.le_mul_of_pos_right _ h) (Nat.mul_le_mul_left _ (by omega))
  rw [sampleCost,faces _ _ _ _ _ _ t (unit_big w) (inside w (y.trans c₁))]
  exact cap u o

def RectangleTest (l : ℕ) :=
  ∀ μ : ℝ, 0 < μ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c,
    band n a → band n b → band n c → ∀ i e, e ≠ 2 → ∀ᶠ w in fine,
      |rectangleValue l a b c i e w| ≤ C*exp (μ*((n:ℝ)/4))

theorem all_from_one (g : RectangleTest l) : AllCross l := by
  intro j μ v
  obtain ⟨C,p,h⟩ := g μ v
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (3*j+1+4)] with n u y
  intro a b c A B D i e t
  filter_upwards [enough_sites,u a b c A B D i e t] with w q x
  apply (one_rectangle A B D y (by omega) t i l w q).trans
  rw [add_mul,one_mul]
  exact add_le_add ((le_add_of_nonneg_left (by positivity)).trans (add_one_le_exp _)) x

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeFour -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma move_bar (u β : ℝ) (l : ℕ) (i : Axis) (x y v t : Site N) :
    bar u β l i x y v = bar u β l i (x+t) (y+t) v := by
  let F := fun U => (localQ u β l (diag i) (x+v) U * localQ u β l (diag i) (y+v) U) *
    (localQ u β l (diag i) x U * localQ u β l (diag i) y U)
  have c : Continuous F :=
    ((local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _)).mul
      ((local_cont _ _ _ _ _).mul (local_cont _ _ _ _ _))
  have h := same_expectation (slide_law t) (fun U => density_slide _ U β l) F c
  simp only [F,ThermalBound.local_slide,add_right_comm x v t,add_right_comm y v t] at h
  exact congrArg Complex.re h

lemma high (N : Shape) (k : ℕ) : site N 2 k + site N 2 (k+1) = site N 2 (2*k+1) := by
  funext j
  by_cases h : j = 2
  · simp [site,h];ring
  simp [site,h]

def corners (N : Shape) (e : Axis) (t : ℕ) : Fin 4 → Site N :=
  ![site N 2 (2*t+1)+site N e t, site N e t, site N 2 (2*t+1), 0]

def four (A : 0 < a) (B : 0 < b) (D : 0 < c) (e : Axis) (w : Mesh 1) :
    Observation 1 4 :=
  ⟨rectangle (arm D) (arm A) (arm B) w,corners _ e (unit w),fun _ _ => 0⟩

lemma four_read (A : 0 < a) (B : 0 < b) (D : 0 < c) (e i : Axis) (l : ℕ) (w : Mesh 1) :
    rectangleValue l a b c i e w = (localRead l (fun _ => diag i) (four A B D e w)).re := by
  rw [rectangleValue,panel,move_bar _ _ _ _ _ _ _ (site _ 2 (unit w+1)),high,neg_add_cancel]
  simp only [bar,zero_add,localRead,prodMean,Fin.prod_univ_succ,Finset.univ_eq_empty,
    prod_empty,mul_one,mul_assoc]
  rfl

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeCoordinates -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

def acrossFlag : Fin 4 → ℕ := ![1,1,0,0]
def alongFlag : Fin 4 → ℕ := ![1,0,1,0]

def codes (e : Axis) (j : Fin 4) (i : Axis) :=
  if i = 2 then 2*alongFlag j else if i = e then acrossFlag j else 0

def shiftCode (j : Fin 4) (i : Axis) := if i = 2 then alongFlag j else 0

def whole (a b c : ℕ) : Axis → ℕ := ![a,b,c]

def shapeAt (a b c : ℕ) (e : Axis) : Samples 4 :=
  (![length a,length b,length c],fun j i => (codes e j i:ℝ) / (2*whole a b c i))

lemma limits (e : Axis) (j : Fin 4) (i : Axis) : codes e j i ≤ 2 ∧ shiftCode j i ≤ 1 := by
  have y : alongFlag j ≤ 1 ∧ acrossFlag j ≤ 1 := by fin_cases j <;> decide
  unfold codes shiftCode
  split_ifs <;> omega

lemma inject (p : e ≠ 2) (j k : Fin 4) (h : j ≠ k) :
    ∃ i, codes e j i ≠ codes e k i := by
  by_contra! y
  have a : acrossFlag j = acrossFlag k := by simpa [codes,p] using y e
  have b : alongFlag j = alongFlag k := by simpa [codes] using y 2
  revert h a b
  clear y
  fin_cases j <;> fin_cases k <;> decide

lemma axes (A : n ≤ a) (B : n ≤ b) (D : n ≤ c) (i : Axis) : n ≤ whole a b c i := by
  fin_cases i
  · exact A
  · exact B
  exact D

lemma separated_four (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (p : e ≠ 2) :
    shapeAt a b c e ∈ separated 4 := by
  constructor
  · intro i
    fin_cases i
    · exact positive (by omega : 0 < a)
    · exact positive (by omega : 0 < b)
    exact positive (by omega : 0 < c)
  intro j k v
  obtain ⟨i,t⟩ := inject p j k v
  refine ⟨i,?_⟩
  have w := axes A B D i
  have x := limits e j i
  have y := limits e k i
  have r := ThermalBound.no_integer (k:=2*whole a b c i) (by omega : codes e j i < _)
    (by omega : codes e k i < _) t
  push_cast at r
  exact r

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeFlags -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma corner_code (N : Shape) (p : e ≠ 2) (j : Fin 4) (i : Axis) (u : ℕ) :
    corners N e u j i = ((u*codes e j i+shiftCode j i:ℕ):ZMod (N i).val) := by
  fin_cases j
  · change site N 2 (2*u+1) i + site N e u i =
      ((u*(if i = 2 then 2*1 else if i = e then 1 else 0) + (if i = 2 then 1 else 0) : ℕ) : ZMod (N i).val)
    by_cases h : i = 2
    · rw [site,site,if_pos h,if_neg (fun w => p (w.symm.trans h)),if_pos h,if_pos h,
        Nat.mul_one,Nat.mul_comm u 2,add_zero]
    rw [site,site,if_neg h,if_neg h,if_neg h,zero_add,Nat.add_zero]
    by_cases d : i = e
    · rw [if_pos d,if_pos d,Nat.mul_one]
    rw [if_neg d,if_neg d,Nat.mul_zero,Nat.cast_zero]
  · change site N e u i =
      ((u*(if i = 2 then 2*0 else if i = e then 1 else 0) + (if i = 2 then 0 else 0) : ℕ) : ZMod (N i).val)
    rw [site,ite_self,Nat.add_zero,Nat.mul_zero]
    by_cases h : i = 2
    · rw [if_neg (fun w => p (w.symm.trans h)),if_pos h,Nat.mul_zero,Nat.cast_zero]
    rw [if_neg h]
    by_cases d : i = e
    · rw [if_pos d,if_pos d,Nat.mul_one]
    rw [if_neg d,if_neg d,Nat.mul_zero,Nat.cast_zero]
  · change site N 2 (2*u+1) i =
      ((u*(if i = 2 then 2*1 else if i = e then 0 else 0) + (if i = 2 then 1 else 0) : ℕ) : ZMod (N i).val)
    rw [site,ite_self,Nat.mul_one]
    by_cases h : i = 2
    · rw [if_pos h,if_pos h,if_pos h,Nat.mul_comm u 2]
    rw [if_neg h,if_neg h,if_neg h,Nat.mul_zero,Nat.add_zero,Nat.cast_zero]
  · change (0 : ZMod (N i).val) =
      ((u*(if i = 2 then 2*0 else if i = e then 0 else 0) + (if i = 2 then 0 else 0) : ℕ) : ZMod (N i).val)
    rw [Nat.mul_zero,ite_self,ite_self,Nat.mul_zero,Nat.add_zero,Nat.cast_zero]

lemma side_value (A : 0 < a) (B : 0 < b) (D : 0 < c) (e i : Axis) (w : Mesh 1) :
    ((four A B D e w).grid.sides i).val = 2*(unit w*whole a b c i) := by
  have g (j : ℕ) (s : 0 < j) : (Chart.length (full w j)).val = 2*(unit w*j) :=
    (max_eq_right (show 1 ≤ full w j by have := full_big w j;omega)).trans (full_eq w s)
  fin_cases i
  · exact g _ A
  · exact g _ B
  exact g _ D

lemma exact_position (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (p : e ≠ 2)
    (j : Fin 4) (i : Axis) (w : Mesh 1) :
    let o := four (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e w
    (o.node j i).val = unit w*codes e j i+shiftCode j i := by
  intro o
  change (corners o.grid.sides e (unit w) j i).val = _
  rw [corner_code _ p]
  apply ZMod.val_natCast_of_lt
  unfold o
  rw [side_value]
  have r := Nat.mul_le_mul_left (unit w) (axes A B D i)
  have t := Nat.mul_le_mul_left (unit w) (limits e j i).1
  have y := (limits e j i).2
  have := unit_big w
  omega

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeArrive -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

lemma position_limit (k d : ℕ) (h : 0 < n) :
    Tendsto (fun w => ((unit w*k+d:ℕ):ℝ) / ((2*(unit w*n):ℕ):ℝ)) fine
      (𝓝 ((k:ℝ)/(2*n))) := by
  have t : Tendsto (fun w => w.a*(unit w:ℝ)) fine (𝓝 (1/3)) :=
    Orbit.ticks_limit shrinks (by norm_num)
  have a := (t.mul_const (k:ℝ)).add (shrinks.mul_const (d:ℝ))
  have b := (t.mul_const (n:ℝ)).const_mul 2
  have y := a.div b (by positivity)
  rw [zero_mul,add_zero,show (1/3:ℝ)*k/(2*(1/3*n)) = k/(2*n:ℝ) by ring] at y
  refine y.congr fun w => ?_
  have v := w.pos
  have z : 0 < (unit w:ℝ) := Nat.cast_pos.mpr (by have := unit_big w;omega)
  simp only [Pi.div_apply]
  push_cast
  field_simp

lemma arrive_four (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (p : e ≠ 2) :
    Tendsto (four (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e)
      fine (approach fieldNode (shapeAt a b c e)) := by
  have z := tendsto_comap_iff.mp (rect_limit (arm (by omega : 0 < c)) (arm (by omega : 0 < a))
    (arm (by omega : 0 < b)) shrinks)
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_)))
  have r := axes A B D i
  refine (position_limit (codes e j i) (shiftCode j i) (by omega : 0 < whole a b c i)).congr fun w => ?_
  let o := four (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c) e w
  change _ = ((o.node j i).val:ℝ) / (o.grid.sides i).val + ((0:ℤ):ℝ)
  unfold o
  rw [exact_position A B D p,side_value,Int.cast_zero,add_zero]

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeTest -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

def FourLimit (l : ℕ) (i : Axis) (W : Samples 4 → ℂ) :=
  Returns fieldNode (localRead l (fun _ : Fin 4 => diag i)) (separated 4) W

lemma rectangle_limit {W : Samples 4 → ℂ} (h : FourLimit l i W)
    (A : 2 ≤ a) (B : 2 ≤ b) (D : 2 ≤ c) (p : e ≠ 2) :
    Tendsto (rectangleValue l a b c i e) fine (𝓝 (W (shapeAt a b c e)).re) := by
  have y := (h.2 _ (separated_four A B D p)).2.comp (arrive_four A B D p)
  exact ((Complex.continuous_re.tendsto _).comp y).congr fun w =>
    (four_read _ _ _ _ _ _ w).symm

def Slow (W : Axis → Samples 4 → ℂ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b c,
    band n a → band n b → band n c → ∀ i e, e ≠ 2 →
      |(W i (shapeAt a b c e)).re| ≤ C*exp (δ*n)

lemma physical_test {W : Axis → Samples 4 → ℂ} (h : ∀ i, FourLimit l i (W i))
    (s : Slow W) : RectangleTest l := by
  intro μ v
  obtain ⟨K,t,p⟩ := s (μ/4) (by positivity)
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [p,eventually_ge_atTop 2] with n q r
  intro a b c A B D i e x
  have y := q _ _ _ A B D i e x
  rw [show μ/4*n=μ*(n/4:ℝ) by ring] at y
  have d := rectangle_limit (h i) (r.trans A.1) (r.trans B.1) (r.trans D.1) x
  have m := d.abs.eventually (gt_mem_nhds (y.trans_lt (lt_add_of_pos_right _
    (exp_pos (μ*(n/4:ℝ))))))
  filter_upwards [m] with w z
  rw [add_mul,one_mul]
  exact z.le

end YMCS.Marked.BoxControl
end

end

/- LocalVolumeMain -/
section
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.BoxControl
open Torus Torus.Rigid Torus.Bridge
open Chart (dim height)
open Half Reversal LinkRP Cyclic
open LengthChange (Match rect count Port change price test avg square side)
variable {N : Shape} {l a b c d j k r s m n : ℕ} {i e : Axis} {u β : ℝ}
variable {P : Period → ℝ} {Y : Samples 2 → ℂ}
variable {x y : Site (rect a b r r)} {X Y' : Site (rect a b r s)}

open Real
open ThermalBound (Scalar EarlyBound probeTime Conclusions)
open Five.Exterior
open Five.Exterior.LimitRank (Accuracy Fast pref)
open CircleCubes (RealizesPair)
variable {z μ C H K : ℝ}
variable {G : Filter (Mesh 1)}

open Shell.Unpaired (Arm rectangle rect_size rect_limit)
open TimeDifferences (row Curvatures)

open CutSpectra SlowModes IntegerTimes
open YMCS.Five.Exterior.Strip hiding row
open Cutoff.Words.Reconstruct (Excited)
open TimeSector (model)
open scoped NNReal ENNReal
open Shell (clockStep later crossed)
variable {q : Mesh 1} {f : Axis}

def Tested (l : ℕ) := ∃ W : Axis → Samples 4 → ℂ, (∀ i, FourLimit l i (W i)) ∧ Slow W

theorem criterion (s : Scalar l r) (h : Tested l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ),
      RealizesPair l (diag i) Y → Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ := by
  obtain ⟨W,g,u⟩ := h
  exact from_cross s (all_from_one (physical_test g u))

theorem nondegenerate (s : Scalar l 1) (h : Tested l) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (i : Axis) (Y : Samples 2 → ℂ), RealizesPair l (diag i) Y →
      ∃ ν : FiniteMeasure Heat, CircleCubes.PlaneLimit atTop id (diag i) Y ν ∧
      ClovDiff.Clean ν μ ∧ (Excited (model ν) ↔ 0 < ThermalBound.signal ν) := by
  obtain ⟨W,g,u⟩ := h
  obtain ⟨μ,v,c⟩ := ThermalBound.one_state s
  refine ⟨μ,v,fun i Y a => ?_⟩
  obtain ⟨b,j⟩ := spatial_values a s (all_from_one (physical_test g u))
  obtain ⟨d,t⟩ := c i Y a b
  obtain ⟨ν,y,⟨z,e,_⟩,f⟩ := (ThermalBound.full_iff a d).mpr j
  exact ⟨ν,y,⟨ThermalBound.atom_null (tendsto_nhds_unique z (t.zero v a)),e⟩,f⟩

theorem from_products (s : Scalar l r) (t : SeparatedProducts l)
    (g : ∀ W : Axis → Samples 4 → ℂ, (∀ i, FourLimit l i (W i)) → Slow W) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i : Axis, ∃ Y, RealizesPair l (diag i) Y ∧
      Conclusions (diag i) Y μ ∧ Limit (diag i) Y μ := by
  have h (i : Axis) : ∃ W, FourLimit l i W :=
    (settles_iff _).mp (t 4 (by decide) (fun _ => diag i))
  choose W u using h
  obtain ⟨μ,v,c⟩ := criterion s ⟨W,u,g W u⟩
  refine ⟨μ,v,fun i => ?_⟩
  obtain ⟨Y,b⟩ := (settles_iff _).mp (t 2 le_rfl (CircleCubes.marks (diag i)))
  exact ⟨Y,b,c i Y b⟩

end YMCS.Marked.BoxControl
end

end
