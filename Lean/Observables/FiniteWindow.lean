import CrossBareGap

/-!
# Finitely many spatial shapes in the one-scale test

Interpolate normalized moments and then the exterior coefficient.
No regularity of an ordered eigenvalue in the spatial lengths is required.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid Strip.Cutoff

variable {F : Box} {D M μ x y a b c t ρ : ℝ} {r m : ℕ}
variable {f : ℝ → ℝ} {X : ℕ → ℝ}

lemma chord_right (h : HeatList f X) (p : 1 ≤ a) (q : a ≤ b)
    (s : f (1/2) - 1/2*c ≤ D) (u : 0 ≤ f a - a*c) (v : f a - a*c ≤ D) :
    |(f b - b*c) - (f a - a*c)| ≤ 2*D*|b-a| := by
  rcases q.eq_or_lt with e|l
  · simp [e]
  have j : 0 < a := one_pos.trans_le p
  have d := u.trans v
  have k := sub_pos.mpr l
  have i : (1:ℝ)/2 < a := by linarith
  have z := (heat_convex h).slope_mono_adjacent (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1/2))
    (Set.mem_Ioi.mpr (j.trans l)) i l
  have w : c - 2*D ≤ (f a - f (1/2))/(a-1/2) := by
    rw [le_div_iff₀ (sub_pos.mpr i)]
    linarith only [s,u,mul_nonneg d (sub_nonneg.mpr p)]
  have n := (le_div_iff₀ k).mp (w.trans z)
  have e : f a ≤ (c+2*D)*a := by
    linarith only [v,d,mul_nonneg d (sub_nonneg.mpr p)]
  have g : f b - f a ≤ (c+2*D)*(b-a) := by
    apply le_of_mul_le_mul_right _ j
    linarith only [press_line h j q,mul_le_mul_of_nonneg_right e k.le]
  rw [abs_of_pos k,abs_le]
  constructor <;> linarith only [g,n]

lemma chord (h : HeatList f X) (p : 1 ≤ a) (q : 1 ≤ b)
    (s : f (1/2) - 1/2*c ≤ D) (u : f a - a*c ∈ Set.Icc 0 D)
    (v : f b - b*c ∈ Set.Icc 0 D) :
    |(f b - b*c) - (f a - a*c)| ≤ 2*D*|b-a| := by
  rcases le_total a b with e|e
  · exact chord_right h p e s u.1 u.2
  rw [abs_sub_comm,abs_sub_comm b a]
  exact chord_right h q e s v.1 v.2

def bottomDensity (F : Box) (r : ℕ) := dens F (width r) (width r) (width r)

lemma cube_box (h : Trace F) (i : t ∈ Set.Icc 1 (width r))
    (j : x ∈ Set.Icc (1/2) (width r)) (k : y ∈ Set.Icc (1/2) (width r))
    (e : cubeDrop F r ≤ D) :
    F t x y - t*x*y*bottomDensity F r ∈ Set.Icc 0 (t*D) := by
  have w : (0:ℝ) < 1/2 := by norm_num
  have p := one_pos.trans_le i.1
  have q := w.trans_le j.1
  have s := w.trans_le k.1
  have l := dens_anti h p q s i.2 j.2 k.2
  have u := dens_anti h w w w ((by norm_num : (1:ℝ)/2 ≤ 1).trans i.1) j.1 k.1
  have b : t*x*y ≤ t*(width r)^2 := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul j.2 k.2 s.le (q.le.trans j.2)) p.le
  have a : F t x y = t*x*y*dens F t x y := by
    rw [LimitRank.dens,mul_div_cancel₀ _ (by positivity)]
  rw [a,← mul_sub]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr l),
    (mul_le_mul b (sub_le_sub u le_rfl) (sub_nonneg.mpr l) (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e p.le)⟩

def trimmed (F : Box) (r : ℕ) (t x y : ℝ) :=
  F t x y - t*x*y*bottomDensity F r

lemma half_side (i : x ∈ Set.Icc 1 (width r)) : x ∈ Set.Icc (1/2) (width r) :=
  ⟨(by norm_num : (1:ℝ)/2 ≤ 1).trans i.1,i.2⟩

lemma chord_line {l : ℝ → ℝ} (h : HeatList f X)
    (i : a ∈ Set.Icc 1 (width r)) (j : b ∈ Set.Icc 1 (width r))
    (e : ∀ s, 0 < s → f s - s*c = l s)
    (v : ∀ s ∈ Set.Icc (1/2) (width r), l s ∈ Set.Icc 0 D) :
    |l b - l a| ≤ 2*D*|b-a| := by
  have p : (0:ℝ) < 1/2 := by norm_num
  have w : (1:ℝ)/2 ≤ width r := (by norm_num : (1:ℝ)/2 ≤ 1).trans (width_ge r)
  rw [← e _ (one_pos.trans_le j.1),← e _ (one_pos.trans_le i.1)]
  apply chord h i.1 j.1
  · rw [e _ p]
    exact (v _ ⟨le_rfl,w⟩).2
  · rw [e _ (one_pos.trans_le i.1)]
    exact v _ (half_side i)
  rw [e _ (one_pos.trans_le j.1)]
  exact v _ (half_side j)

lemma vary_x (h : Trace F) (p : t ∈ Set.Icc 1 (width r))
    (i : a ∈ Set.Icc 1 (width r)) (j : b ∈ Set.Icc 1 (width r))
    (q : y ∈ Set.Icc 1 (width r)) (e : cubeDrop F r ≤ D) :
    |trimmed F r t b y - trimmed F r t a y| ≤ 2*(t*D)*|b-a| := by
  have u := one_pos.trans_le p.1
  have v := one_pos.trans_le q.1
  apply chord_line (l:=fun s => trimmed F r t s y) (c:=t*y*bottomDensity F r)
    (h.lists v u).choose_spec i j
  · intro s hs
    unfold trimmed
    rw [h.turn hs v u]
    ring
  exact fun _ k => cube_box h p k (half_side q) e

lemma vary_y (h : Trace F) (p : t ∈ Set.Icc 1 (width r))
    (q : x ∈ Set.Icc 1 (width r)) (i : a ∈ Set.Icc 1 (width r))
    (j : b ∈ Set.Icc 1 (width r)) (e : cubeDrop F r ≤ D) :
    |trimmed F r t x b - trimmed F r t x a| ≤ 2*(t*D)*|b-a| := by
  have u := one_pos.trans_le p.1
  have v := one_pos.trans_le q.1
  apply chord_line (l:=fun s => trimmed F r t x s) (c:=t*x*bottomDensity F r)
    (h.lists u v).choose_spec i j
  · intro s hs
    unfold trimmed
    rw [h.turn u v hs]
    ring
  exact fun _ k => cube_box h p (half_side q) k e

def travel (a b : ℝ × ℝ) := |a.1-b.1| + |a.2-b.2|

variable {u v : ℝ × ℝ}

lemma move_box (h : Trace F) (p : t ∈ Set.Icc 1 (width r))
    (i : u ∈ shapeWindow r) (j : v ∈ shapeWindow r) (e : cubeDrop F r ≤ D) :
    |trimmed F r t u.1 u.2 - trimmed F r t v.1 v.2| ≤ 2*(t*D)*travel u v := by
  rw [travel,mul_add]
  exact (abs_sub_le _ (trimmed F r t v.1 u.2) _).trans (add_le_add
    (vary_x h p j.1 i.1 i.2 e) (vary_y h p j.1 j.2 i.2 e))

def logPower (F : Box) (u : ℝ × ℝ) (m : ℕ) :=
  F m u.1 u.2 - m * F 1 u.1 u.2

def probMoment (F : Box) (u : ℝ × ℝ) (m : ℕ) := exp (logPower F u m)

lemma logPower_trim (F : Box) (r : ℕ) (u : ℝ × ℝ) (m : ℕ) :
    logPower F u m = trimmed F r m u.1 u.2 - m * trimmed F r 1 u.1 u.2 := by
  unfold logPower trimmed
  ring

lemma logPower_le (h : Trace F) (i : u ∈ shapeWindow r) (p : 0 < m) :
    logPower F u m ≤ 0 := by
  obtain ⟨a,b⟩ := positive_sides i
  have q := power_bound (h.lists a b).choose_spec one_pos p
  rw [mul_one,← exp_nat_mul,exp_le_exp] at q
  exact sub_nonpos.mpr q

lemma exp_inc (p : a ≤ 0) (q : b ≤ a) : exp a - exp b ≤ a-b := by
  have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at v
  linarith only [v,mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr (exp_le_one_iff.mpr p))]

lemma exp_close (p : a ≤ 0) (q : b ≤ 0) : |exp a - exp b| ≤ |a-b| := by
  rcases le_total b a with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr e)),abs_of_nonneg (sub_nonneg.mpr e)]
    exact exp_inc p e
  rw [abs_sub_comm,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr e)),
    abs_of_nonneg (sub_nonneg.mpr e)]
  exact exp_inc q e

lemma move_power (h : Trace F) (i : u ∈ shapeWindow r) (j : v ∈ shapeWindow r)
    (e : cubeDrop F r ≤ D) (p : 0 < m) (q : m ≤ r+1) :
    |probMoment F u m - probMoment F v m| ≤ 4*m*D*travel u v := by
  have l : (1:ℝ) ≤ m := by exact_mod_cast p
  have k : (m:ℝ) ≤ degree r := by unfold degree; exact_mod_cast q
  have b := move_box h (t:=m) ⟨l,by unfold width; linarith⟩ i j e
  have c := move_box h (t:=1) ⟨le_rfl,width_ge r⟩ i j e
  refine (exp_close (logPower_le h i p) (logPower_le h j p)).trans ?_
  rw [logPower_trim F r u,logPower_trim F r v,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le l)]
  linarith only [b,mul_le_mul_of_nonneg_left c (zero_le_one.trans l)]

lemma prob_scale (h : HeatList (fun t => F t u.1 u.2) X) (n : ℕ) :
    coefficient (probMoment F u) n =
      (mass (thermal X 1))⁻¹ ^ n * Exterior.u (thermal X 1) n := by
  rw [Exterior.u,← scale_input]
  apply coefficient_agree
  intro m p _
  rw [probMoment,logPower,exp_sub,exp_nat_mul,moments_eq h one_pos p,mul_one,mass,
    (thermal_sum h one_pos).tsum_eq,rpow_one,inv_div,div_pow]
  have j := h.top
  have k := pow_pos j m
  field_simp

lemma prob_bounded (h : Trace F) (i : u ∈ shapeWindow r) (n : ℕ) :
    |coefficient (probMoment F u) n| ≤ 1 := by
  obtain ⟨a,b⟩ := positive_sides i
  obtain ⟨Y,q⟩ := h.lists a b
  have l := thermal_list q one_pos
  have p := one_pos.trans_le (mass_one l)
  have v : Exterior.u (thermal Y 1) n ≤ mass (thermal Y 1)^n :=
    le_of_tendsto' (u_limit l _) (fun _ => elem_mass l _ _)
  rw [prob_scale q,abs_of_nonneg (mul_nonneg (by positivity) (u_nn l n)),inv_pow,
    inv_mul_le_iff₀ (pow_pos p n),mul_one]
  exact v

/-- For probability moments the Newton error grows only linearly in the degree. -/
lemma probability_newton {P Q : ℕ → ℝ} {K : ℝ} (n m : ℕ) (p : 0 < m)
    (v : ∀ i, |coefficient Q i| ≤ 1)
    (h : ∀ i, 0 < i → i ≤ n+m → |P i| ≤ 1 ∧ |P i-Q i| ≤ K*i) :
    |newton P n m - newton Q n m| ≤ K*(n+1:ℝ)*(n+m:ℝ) := by
  induction n generalizing m with
  | zero => simpa [newton] using (h m p (by omega)).2
  | succ n ih =>
    have b := ih 1 one_pos (fun i a _ => h i a (by omega))
    have t := ih (m+1) (by omega) (fun i a _ => h i a (by omega))
    have w : |newton P n 1 / (n+1:ℝ) - newton Q n 1 / (n+1:ℝ)| ≤ K*(n+1:ℝ) := by
      rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
        div_le_iff₀ (by positivity)]
      simpa using b
    have u := v (n+1)
    rw [coefficient] at u
    have a := h m p (by omega)
    have c := product_error a.1 u a.2 w
    rw [newton,newton,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add c t).trans ?_)
    push_cast
    exact le_of_eq (by ring)

def probExterior (F : Box) (r : ℕ) (u : ℝ × ℝ) :=
  coefficient (probMoment F u) (r+1)

theorem move_exterior (h : Trace F) (i : u ∈ shapeWindow r) (j : v ∈ shapeWindow r)
    (e : cubeDrop F r ≤ D) :
    |probExterior F r u - probExterior F r v| ≤ 4*degree r*D*travel u v := by
  have cmp (m : ℕ) (p : 0 < m) (q : m ≤ r+1) :
      |probMoment F u m| ≤ 1 ∧
      |probMoment F u m - probMoment F v m| ≤ 4*D*travel u v*m := by
    constructor
    · rw [probMoment,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (logPower_le h i p)
    exact (move_power h i j e p q).trans_eq (by ring)
  have l := probability_newton r 1 one_pos (prob_bounded h j) cmp
  rw [probExterior,probExterior,coefficient,coefficient,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (r:ℝ)+1),div_le_iff₀ (by positivity)]
  exact l.trans_eq (by unfold degree; push_cast; ring)

lemma prob_tail (a : HeatList (fun t => F t u.1 u.2) X) (r : ℕ) :
    probExterior F r u ≤ fraction X r 1 := by
  have h := thermal_list a one_pos
  have p := one_pos.trans_le (mass_one h)
  rw [probExterior,prob_scale a,inv_pow,inv_mul_le_iff₀ (pow_pos p _),
    fraction,pow_succ,mul_assoc,mul_div_cancel₀ _ p.ne',mul_comm]
  exact u_outside h r

lemma prob_test (h : Trace F) (i : u ∈ shapeWindow r) (e : cubeDrop F r ≤ D)
    (a : HeatList (fun t => F t u.1 u.2) X) (z : Above X r M) :
    probExterior F r u ≤ exp ((D-M)/2) := by
  refine (prob_tail a r).trans ((fraction_bound a z one_pos).trans (exp_le_exp.mpr ?_))
  linarith only [(cube_control h i.1 i.2).trans e]

lemma prob_restore (a : HeatList (fun t => F t u.1 u.2) X) (j : 0 < r) (m : 0 < μ)
    (e : probExterior F r u ≤ allowance r μ 1 / (degree r)^(r+1)) :
    Exterior.u (thermal X 1) (r+1) ≤ allowance r μ 1 := by
  have h := thermal_list a one_pos
  have p := one_pos.trans_le (mass_one h)
  have l := allowance_pos r μ 1
  have b : allowance r μ 1 < 1 := by
    refine lt_of_le_of_lt ?_ (allowance_small j m one_pos)
    exact (le_mul_of_one_le_left l.le (cost_one r)).trans
      (le_mul_of_one_le_left (mul_pos (cost_pos r) l).le (cost_one r))
  refine (unscale h (Nat.succ_pos r) l.le b ?_).2
  rw [probExterior,prob_scale a,inv_pow,inv_mul_le_iff₀ (pow_pos p _)] at e
  rw [div_pow,show (↑(r+1):ℝ) = degree r by simp [degree]]
  exact e.trans_eq (by rw [← mul_div_assoc,div_mul_eq_mul_div])

def ShapeNet (U : Finset (ℝ × ℝ)) (r : ℕ) (ρ : ℝ) :=
  (↑U : Set (ℝ × ℝ)) ⊆ shapeWindow r ∧
    ∀ u ∈ shapeWindow r, ∃ v ∈ U, travel u v ≤ ρ

def Budget (r : ℕ) (D M μ ρ : ℝ) :=
  exp ((D-M)/2) + 4*degree r*D*ρ ≤ allowance r μ 1 / (degree r)^(r+1)

variable {U : Finset (ℝ × ℝ)}

lemma prob_shift (F : Box) (r : ℕ) (u : ℝ × ℝ) (z : ℝ) :
    probExterior (shifted F z) r u = probExterior F r u := by
  apply coefficient_agree
  intro i _ _
  unfold probMoment logPower shifted
  congr 1
  ring

theorem net_start (h : Trace F) (j : 0 < r) (m : 0 < μ) (d : 0 ≤ D)
    (e : cubeDrop F r ≤ D) (b : Budget r D M μ ρ) (w : ShapeNet U r ρ)
    (q : ∀ v ∈ U, probExterior F r v ≤ exp ((D-M)/2)) (z : ℝ) :
    startTest (shifted F z) r 1 μ := by
  intro x i y k X a
  simp only [mul_one] at a
  have l : (x,y) ∈ shapeWindow r := ⟨i,k⟩
  obtain ⟨v,hv,t⟩ := w.2 (x,y) l
  apply prob_restore (u:=(x,y)) a j m
  rw [prob_shift]
  have s := (le_abs_self _).trans (move_exterior h l (w.1 hv) e)
  have p := (zero_le_one.trans (degree_one r))
  have c := s.trans (mul_le_mul_of_nonneg_left t (by positivity))
  unfold Budget at b
  linarith only [c,b,q v hv]

variable {g R S : ℝ} {k : ℤ} {P : Period → ℝ} {α w : ℕ → ℝ}

theorem net_route (a : Profile α w g k P) (p : ∀ i, 0 < α i)
    (l : Tendsto α atTop (𝓝[>] 0)) (c : 0 < R) (o : 0 < g) (j : 0 < r)
    (kP : Candidate g k P) (m : 0 < μ) (d : 0 ≤ D)
    (e : cubeDrop (box P R) r ≤ D) (b : Budget r D M μ ρ) (n : ShapeNet U r ρ)
    (t : PanelTests α w g k R r M ↑U) (z : ℝ) :
    Result (box (slide P z) R) r ∧ ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  have h := actual_trace o kP c 0
  rw [show slide P 0 = P by funext L; simp [slide]] at h
  have q : ∀ v ∈ U, probExterior (box P R) r v ≤ exp ((D-M)/2) := by
    intro v hv
    obtain ⟨u,i⟩ := positive_sides (n.1 hv)
    obtain ⟨T,bT⟩ := t v hv
    obtain ⟨X,hX⟩ := h.lists u i
    exact prob_test h (n.1 hv) e hX (panel_above a p l c u i T bT hX)
  have s : startTest (box (slide P z) R) r 1 μ := by
    rw [shift_box]
    exact net_start h j m d e b n q _
  have f := actual_trace o kP c z
  have v := (eventual_rank f j m s).result f
  exact ⟨v,Strip.plane_gap v⟩

def spacing (r n : ℕ) := (width r - 1)/(n:ℝ)
def center (r n i : ℕ) := 1 + ((i:ℝ) + 1/2)*spacing r n
def centers (r n : ℕ) := (range n).image (center r n)
def testShapes (r n : ℕ) := centers r n ×ˢ centers r n

variable {n : ℕ}

lemma spacing_pos (r : ℕ) (p : 0 < n) : 0 < spacing r n := by
  have l : 1 < width r := by unfold width; linarith [degree_one r]
  exact div_pos (sub_pos.mpr l) (by positivity)

lemma spacing_mul (r : ℕ) (p : 0 < n) : n*spacing r n = width r - 1 := by
  rw [spacing,mul_div_cancel₀ _ (by positivity)]

lemma center_inside (p : 0 < n) (i : x ∈ centers r n) : x ∈ Set.Icc 1 (width r) := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp i
  have v : (m:ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hm
  have l := spacing_pos r p
  have a := mul_le_mul_of_nonneg_right v l.le
  rw [spacing_mul r p] at a
  unfold center
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma nearby_center (p : 0 < n) (h : x ∈ Set.Icc 1 (width r)) :
    ∃ y ∈ centers r n, |x-y| ≤ spacing r n/2 := by
  let t := (x-1)/spacing r n
  have u := spacing_pos r p
  have l : 0 ≤ t := div_nonneg (sub_nonneg.mpr h.1) u.le
  have v : t ≤ n := by
    rw [show t = (x-1)/spacing r n from rfl,div_le_iff₀ u,spacing_mul r p]
    exact sub_le_sub h.2 le_rfl
  let m := min ⌊t⌋₊ (n-1)
  have a : (m:ℝ) ≤ t :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le l)
  have b : t ≤ (m:ℝ)+1 := by
    rcases le_total ⌊t⌋₊ (n-1) with j|j
    · rw [show m = ⌊t⌋₊ from min_eq_left j]
      exact (Nat.lt_floor_add_one t).le
    rw [show m = n-1 from min_eq_right j,Nat.cast_sub p,Nat.cast_one,sub_add_cancel]
    exact v
  have i : m < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
  refine ⟨center r n m,mem_image.mpr ⟨m,mem_range.mpr i,rfl⟩,?_⟩
  have e := (le_div_iff₀ u).mp a
  have f := (div_le_iff₀ u).mp b
  rw [center,abs_le]
  constructor <;> linarith only [e,f]

theorem centers_net (r : ℕ) (p : 0 < n) : ShapeNet (testShapes r n) r (spacing r n) := by
  constructor
  · intro u hu
    have a := mem_product.mp (show u ∈ testShapes r n from hu)
    exact ⟨center_inside p a.1,center_inside p a.2⟩
  intro u hu
  obtain ⟨x,hx,e⟩ := nearby_center p hu.1
  obtain ⟨y,hy,f⟩ := nearby_center p hu.2
  exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,(add_le_add e f).trans_eq (add_halves _)⟩

lemma shapes_count (r n : ℕ) : (testShapes r n).card ≤ n^2 := by
  have q : (centers r n).card ≤ n := card_image_le.trans_eq (card_range n)
  rw [testShapes,card_product,sq]
  exact Nat.mul_le_mul q q

lemma budget_possible (p : 0 < r) (d : 0 ≤ D) (l : D + overhead r < M) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ n : ℕ, 0 < n ∧ Budget r D M μ (spacing r n) := by
  let μ := (M - (D+overhead r)) / (4*r)
  have v : 0 < (4:ℝ)*r := by positivity
  have a : 0 < μ := div_pos (sub_pos.mpr l) v
  have c : 4*(r:ℝ)*μ = M-(D+overhead r) := mul_div_cancel₀ _ v.ne'
  have j := one_pos.trans_le (degree_one r)
  let ε := allowance r μ 1 / degree r^(r+1) - exp ((D-M)/2)
  have i : 0 < ε := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (pow_pos j _),← log_lt_log_iff (mul_pos (exp_pos _) (pow_pos j _))
      (allowance_pos ..),log_mul (exp_pos _).ne' (pow_pos j _).ne',log_exp,log_pow,allowance_log]
    push_cast
    unfold overhead at c l
    linarith only [c,l]
  have h := sub_nonneg.mpr (width_ge r)
  obtain ⟨n,hn⟩ := exists_nat_gt (4*degree r*D*(width r-1)/ε)
  have u : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine ⟨μ,a,n,by exact_mod_cast u,?_⟩
  rw [Budget,add_comm,← le_sub_iff_add_le,spacing,← mul_div_assoc,div_le_iff₀ u]
  exact ((div_lt_iff₀ i).mp hn).le.trans_eq (mul_comm _ _)

/-- Choose the test shapes from the numerical targets alone. Each chosen
shape still requires estimates arbitrarily far along a cutoff sequence. -/
theorem finite_panel_gap (j : 0 < r) (d : 0 ≤ D) (l : D + overhead r < M) :
    ∃ n : ℕ, 0 < n ∧ ∀ {g R S : ℝ} {k : ℤ} {P : Period → ℝ} {α w : ℕ → ℝ},
      Profile α w g k P → (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
      0 < R → 0 < S → 0 < g → Candidate g k P →
      (∃ᶠ o in base S (1/2*R), rawDrop g k r o ≤ D) →
      PanelTests α w g k R r M ↑(testShapes r n) → ∀ z : ℝ,
      Result (box (slide P z) R) r ∧
        ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  obtain ⟨μ,m,n,q,b⟩ := budget_possible j d l
  refine ⟨n,q,?_⟩
  intro g R S k P α w a p e c s h kP f t z
  have x := le_of_tendsto_of_frequently (raw_drop_limit h kP c s r) f
  exact net_route a p e c h j kP m d x b (centers_net r q) t z

#print axioms chord_right
#print axioms chord
#print axioms cube_box
#print axioms half_side
#print axioms chord_line
#print axioms vary_x
#print axioms vary_y
#print axioms move_box
#print axioms logPower_trim
#print axioms logPower_le
#print axioms exp_inc
#print axioms exp_close
#print axioms move_power
#print axioms prob_scale
#print axioms prob_bounded
#print axioms probability_newton
#print axioms move_exterior
#print axioms prob_tail
#print axioms prob_test
#print axioms prob_restore
#print axioms prob_shift
#print axioms net_start
#print axioms net_route
#print axioms spacing_pos
#print axioms spacing_mul
#print axioms center_inside
#print axioms nearby_center
#print axioms centers_net
#print axioms shapes_count
#print axioms budget_possible
#print axioms finite_panel_gap

end YMCS.Five.Exterior.Slab
