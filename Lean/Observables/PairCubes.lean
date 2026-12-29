import RawWindow

/-!
# The one-state case needs only two cubes

On the same lattice spacing compare the cube obtained by doubling every
count with eight copies of the starting cube. All bulk terms cancel.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid

variable {F : Box} {x y R S g z : ℝ} {k : ℤ} {P : Period → ℝ}

def doubleRatio (F : Box) := exp (F 2 2 2 - 8*F 1 1 1)

lemma double_shift (F : Box) (b : ℝ) : doubleRatio (shifted F b) = doubleRatio F := by
  unfold doubleRatio shifted
  congr 1
  ring

lemma double_density (h : Trace F) (i : x ∈ Set.Icc 1 2) (j : y ∈ Set.Icc 1 2) :
    F 2 2 2 - 8*F 1 1 1 ≤ F 2 x y - 2*F 1 x y := by
  have u := one_pos.trans_le i.1
  have v := one_pos.trans_le j.1
  have w : (1:ℝ) ≤ 2 := by norm_num
  have a := dens_anti h one_pos one_pos one_pos le_rfl i.1 j.1
  have b := dens_anti h (by norm_num : (0:ℝ) < 2) u v le_rfl i.2 j.2
  have d := dens_anti h one_pos u v w le_rfl le_rfl
  have p : 2*x*y ≤ 8 := by
    linarith only [mul_le_mul i.2 j.2 v.le (by norm_num)]
  have q := mul_le_mul p (sub_le_sub a b) (sub_nonneg.mpr d) (by norm_num)
  have e : 2*x*y*(dens F 1 x y - dens F 2 x y) = 2*F 1 x y - F 2 x y := by
    unfold LimitRank.dens
    field_simp
  rw [e] at q
  unfold LimitRank.dens at q
  linarith only [q]

theorem double_control (h : Trace F) (e : 399/400 ≤ doubleRatio F) :
    control F 1 2 (budget Exterior.rate 1) := by
  intro x i y j
  rw [loss,miss,mul_one,unit_budget]
  have q := e.trans (exp_le_exp.mpr (double_density h i j))
  linarith only [q]

theorem double_window (h : Trace F) (e : 399/400 ≤ doubleRatio F) (n : ℕ)
    (i : x ∈ Set.Icc ((2:ℝ)^n) (2^n*2)) (j : y ∈ Set.Icc ((2:ℝ)^n) (2^n*2)) :
    window F x y (2^n) Exterior.rate :=
  window_of_budget (by positivity) rate_pos.le
    (iterate h rate_pos.le (by norm_num) (double_control h e) n x i y j)

lemma double_patch (S : Spectrum F) (e : 399/400 ≤ doubleRatio F) :
    ∃ n : ℕ, Expanding S 1 (2^n) := by
  have p := fuel_pos 1 0
  obtain ⟨n,m⟩ := pow_unbounded_of_one_lt ((9/(fuel 1 0))/Exterior.rate)
    (by norm_num : (1:ℝ) < 2)
  let T := (2:ℝ)^n
  have t : 0 < T := by unfold T; positivity
  have a : 9*exp (-Exterior.rate*T) ≤ fuel 1 0 := by
    have u : 9/fuel 1 0 ≤ exp (Exterior.rate*T) := by
      unfold T
      linarith only [(div_lt_iff₀ rate_pos).mp m,add_one_le_exp (Exterior.rate*2^n)]
    rw [neg_mul,exp_neg,mul_inv_le_iff₀ (exp_pos _)]
    exact ((div_le_iff₀ p).mp u).trans_eq (mul_comm _ _)
  have l := iterate S.tr rate_pos.le (by norm_num) (double_control S.tr e) n
  have b := Exterior.enlarge S.tr t (show 2*T ≤ T*2 from (mul_comm _ _).le)
    (by unfold budget; positivity) l
  have i {x : ℝ} (hx : x ∈ Exterior.wide 1) : x*T ∈ Set.Icc T (2*(T*2)) := by
    have d : x ≤ 4 := by
      have q := hx.2
      norm_num [degree] at q
      exact q
    exact ⟨le_mul_of_one_le_left t.le hx.1,by linarith only [mul_le_mul_of_nonneg_right d t.le]⟩
  refine ⟨n,expanding_of_patch one_pos t ?_⟩
  intro x hx y hy
  have w := S.heat _ _ (mul_pos (wide_pos hx) t) (mul_pos (wide_pos hy) t)
  have c := b _ (i hx) _ (i hy)
  have v : miss (fun s => F s (x*T) (y*T)) T ≤ fuel 1 0 / 324 := by
    refine c.trans ?_
    unfold budget
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right a (by norm_num)
  have q : fuel 1 0 ≤ 1 := by simpa using (fuel_small 1 0 (Nat.zero_le 8)).le
  have r := (rest_linear w t).trans (mul_le_mul_of_nonneg_left v (exp_pos _).le)
  have d : exp (F T (x*T) (y*T)) ≤ 2 * S.L (x*T) (y*T) 0 ^ T := by
    linarith only [r,top_plus w t,mul_le_mul_of_nonneg_left q (exp_pos (F T (x*T) (y*T))).le,
      exp_pos (F T (x*T) (y*T))]
  refine pair_bound (thermal_list w t) p.le q ?_
  rw [mass,(thermal_sum w t).tsum_eq,div_le_iff₀ (rpow_pos_of_pos w.top _)]
  linarith only [r,top_plus w t,mul_le_mul_of_nonneg_right d p.le]

theorem double_result (h : Trace F) (e : 399/400 ≤ doubleRatio F) : Result F 1 := by
  obtain ⟨S⟩ := spectra h
  obtain ⟨n,v⟩ := double_patch S e
  have p : 0 < (2:ℝ)^n := by positivity
  obtain ⟨z,w⟩ := v.pressure p
  obtain ⟨A,_,l⟩ := v.cube_limit p w
  have q := v.uniform p w l
  obtain ⟨d,i,j,b⟩ := v.integer p w q
  have u : Stable F 1 := ⟨z,d,i,j,by rwa [← b,log_exp]⟩
  exact u.result h

def rawDouble (g : ℝ) (k : ℤ) (o : Mesh S) := doubleRatio (Five.raw g k o)

lemma double_cancel (p : 0 < g) (k : ℤ) (o : Mesh S) :
    rawDouble g k o = doubleRatio (measured g k Five.enlarge o) := by
  rw [rawDouble,doubleRatio,doubleRatio,pt222.read p k o,pt111.read p k o]
  congr 1
  ring

theorem raw_double_limit (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S) :
    Tendsto (rawDouble g k) (base S R) (𝓝 (doubleRatio (box P R))) := by
  have u : 0 < 1*R := by positivity
  have v : 0 < 2*R := by positivity
  have j := mesh_log p a b (cell_live u u u) (pt111.follow S R)
  have l := mesh_log p a b (cell_live v v v) (pt222.follow S R)
  have e : doubleRatio (box (relative P S) R) = doubleRatio (box P R) := by
    rw [relative,shift_box,double_shift]
  rw [← e]
  exact (l.sub (j.const_mul (8:ℝ))).rexp.congr fun o => (double_cancel p k o).symm

def TwoCubes (g : ℝ) (k : ℤ) (S R : ℝ) :=
  ∃ᶠ o in base S R, 399/400 ≤ rawDouble g k o

theorem two_cube_gap (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    (f : TwoCubes g k S R) (z : ℝ) :
    Result (box (slide P z) R) 1 ∧
    (∀ n : ℕ, ∀ x ∈ Set.Icc ((2:ℝ)^n) (2^n*2), ∀ y ∈ Set.Icc ((2:ℝ)^n) (2^n*2),
      window (box (slide P z) R) x y (2^n) Exterior.rate) ∧
    ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  have h := actual_trace p a c z
  have e : 399/400 ≤ doubleRatio (box (slide P z) R) := by
    rw [shift_box,double_shift]
    exact ge_of_tendsto_of_frequently (raw_double_limit p a c b) f
  have q := double_result h e
  exact ⟨q,fun n _ i _ j => double_window h e n i j,Strip.plane_gap q⟩

theorem double_late (h : Result (box P R) 1) (c : 0 < R) :
    Tendsto (fun L => doubleRatio (box P L)) atTop (𝓝 1) := by
  obtain ⟨z,d,μ,i,j,_,l,_⟩ := h
  rw [show d = 1 by omega,Nat.cast_one,log_one] at l
  have a : (1:ℝ)/2 ≤ 1 := by norm_num
  have b : (1:ℝ)/2 ≤ 2 := by norm_num
  have v := ((large_box l c b b b).sub ((large_box l c a a a).const_mul (8:ℝ))).rexp
  rw [mul_zero,sub_zero,exp_zero] at v
  exact v.congr fun L => double_shift _ _

theorem two_cube_iff (p : 0 < g) (a : Candidate g k P) (b : 0 < S) :
    (∃ R, 0 < R ∧ TwoCubes g k S R) ↔ ∃ R, 0 < R ∧ Result (box P R) 1 := by
  constructor
  · rintro ⟨R,c,f⟩
    have u := (two_cube_gap.{0} p a c b f 0).1
    rw [show slide P 0 = P by funext L; simp [slide]] at u
    exact ⟨R,c,u⟩
  rintro ⟨R,c,h⟩
  have q := (double_late h c).eventually (lt_mem_nhds (by norm_num : (399:ℝ)/400 < 1))
  obtain ⟨L,l,v⟩ := ((eventually_gt_atTop 0).and q).exists
  haveI := base_live b l
  exact ⟨L,l,((raw_double_limit p a l b).eventually (lt_mem_nhds v)).frequently.mono
    fun _ e => le_of_lt e⟩

#print axioms double_shift
#print axioms double_density
#print axioms double_control
#print axioms double_window
#print axioms double_patch
#print axioms double_result
#print axioms double_cancel
#print axioms raw_double_limit
#print axioms two_cube_gap
#print axioms double_late
#print axioms two_cube_iff

end YMCS.Five.Exterior.Slab
