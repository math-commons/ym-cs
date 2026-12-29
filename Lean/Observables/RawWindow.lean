import FiniteWindow

/-!
# A finite collection of partition function inequalities on one mesh

The grid, the two comparison cubes and every integer multiple of the
time direction are obtained by copying the side counts of a single mesh.
The cutoff may be arbitrarily fine. No rate of convergence is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid

variable {g R S D M μ x y a b c t ρ : ℝ} {r m n : ℕ}
variable {k : ℤ} {P : Period → ℝ} {u : ℝ × ℝ}

def replicateSides (N : Shape) (o : Mesh S) : Mesh S :=
  ⟨o.a,o.pos,fun i => N i * o.sides i,
    fun i => (o.counts i).trans (Nat.le_mul_of_pos_left _ (N i).pos),
    o.ref,o.ref_count,o.nearest⟩

lemma replicate_length (N : Shape) (o : Mesh S) (i : Axis) :
    lengths (replicateSides N o) i = ((N i).val:ℝ) * lengths o i := by
  change o.a * (↑((N i).val*(o.sides i).val):ℝ) = _ * (o.a * (o.sides i).val)
  push_cast
  ring

lemma replicate_limit (N : Shape) {L H : Period} (e : ∀ i, H i = (N i).val * L i) :
    Tendsto (replicateSides N) (approach thermalNode L : Filter (Mesh S))
      (approach thermalNode H) := by
  have a : Tendsto thermalNode (approach thermalNode L : Filter (Mesh S))
      (𝓝 ((0:ℝ),L)) := tendsto_comap
  apply tendsto_comap_iff.mpr
  refine a.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  rw [e i]
  exact ((tendsto_pi_nhds.mp a.snd_nhds i).const_mul _).congr fun o =>
    (replicate_length N o i).symm

def timeCopies (m : ℕ+) : Shape := ![1,1,m]

lemma time_volume (m : ℕ+) (o : Mesh S) :
    volumeRatio (replicateSides (timeCopies m) o) = (m.val:ℝ) * volumeRatio o := by
  unfold volumeRatio
  rw [Fin.prod_univ_three,Fin.prod_univ_three,replicate_length,replicate_length,replicate_length]
  change (↑(1:ℕ)*lengths o 0)*(↑(1:ℕ)*lengths o 1)*((m.val:ℝ)*lengths o 2) /
    (o.a*o.ref.val)^3 = _
  push_cast
  ring

lemma time_limit (m : ℕ+) (R x y S : ℝ) :
    Tendsto (replicateSides (timeCopies m))
      (approach thermalNode (cell R (x*R) (y*R)) : Filter (Mesh S))
      (approach thermalNode (cell (m.val*R) (x*R) (y*R))) := by
  apply replicate_limit
  intro i
  fin_cases i
  · change x*R = (↑(1:ℕ):ℝ)*(x*R)
    simp
  · change y*R = (↑(1:ℕ):ℝ)*(y*R)
    simp
  rfl

def rawMoment (g : ℝ) (k : ℤ) (o : Mesh S) (m : ℕ) :=
  if h : 0 < m then
    exp (physicalLog g k (replicateSides (timeCopies ⟨m,h⟩) o) - m*physicalLog g k o)
  else 0

lemma moment_cancel (p : 0 < g) (k : ℤ) (o : Mesh S) (h : 0 < m) :
    rawMoment g k o m =
      exp (readLog g k (replicateSides (timeCopies ⟨m,h⟩) o) - m*readLog g k o) := by
  rw [rawMoment,dif_pos h]
  simp only [readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,log_exp,time_volume]
  have e : referenceLog g k (replicateSides (timeCopies ⟨m,h⟩) o) = referenceLog g k o := rfl
  rw [e]
  congr 1
  ring!

abbrev shapeFilter (S R : ℝ) (u : ℝ × ℝ) : Filter (Mesh S) :=
  approach thermalNode (cell R (u.1*R) (u.2*R))

theorem raw_moment_limit (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (s : 0 < S)
    (i : 0 < u.1) (j : 0 < u.2) (h : 0 < m) :
    Tendsto (fun o => rawMoment g k o m) (shapeFilter S R u)
      (𝓝 (probMoment (box P R) u m)) := by
  have v := mul_pos i c
  have w := mul_pos j c
  have q := mesh_log p a s (cell_live c v w)
    (show Tendsto id (shapeFilter S R u) (shapeFilter S R u) from tendsto_id)
  have b : 0 < (m:ℝ)*R := by positivity
  have l := mesh_log p a s (cell_live b v w) (time_limit ⟨m,h⟩ R u.1 u.2 S)
  have f : probMoment (box P R) u m = exp
      (relative P S (cell (m*R) (u.1*R) (u.2*R)) -
        m*relative P S (cell R (u.1*R) (u.2*R))) := by
    unfold probMoment logPower box relative slide
    rw [one_mul]
    congr 1
    change _ = P _ + (m*R)*(u.1*R)*(u.2*R)*_ -
      m*(P _ + R*(u.1*R)*(u.2*R)*_)
    ring
  rw [f]
  exact (l.sub (q.const_mul (m:ℝ))).rexp.congr fun o => (moment_cancel p k o h).symm

lemma newton_continuous {ι : Type*} {l : Filter ι} {V : ι → ℕ → ℝ} {W : ℕ → ℝ}
    (n m : ℕ) (h : 0 < m)
    (p : ∀ i, 0 < i → i ≤ n+m → Tendsto (fun o => V o i) l (𝓝 (W i))) :
    Tendsto (fun o => newton (V o) n m) l (𝓝 (newton W n m)) := by
  induction n generalizing m with
  | zero => exact p m h (by omega)
  | succ n ih =>
    have u := ih 1 one_pos (fun i a _ => p i a (by omega))
    have v := ih (m+1) (by omega) (fun i a _ => p i a (by omega))
    simp only [newton]
    exact ((p m h (by omega)).mul (u.div_const _)).sub v

def rawExterior (g : ℝ) (k : ℤ) (r : ℕ) (o : Mesh S) :=
  coefficient (rawMoment g k o) (r+1)

theorem raw_exterior_limit (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (s : 0 < S)
    (i : 0 < u.1) (j : 0 < u.2) (r : ℕ) :
    Tendsto (rawExterior g k r) (shapeFilter S R u) (𝓝 (probExterior (box P R) r u)) := by
  have e := newton_continuous (l:=shapeFilter S R u) (V:=rawMoment g k)
    (W:=probMoment (box P R) u) r 1 one_pos (fun _ h _ => raw_moment_limit p a c s i j h)
  unfold rawExterior probExterior
  simp only [coefficient]
  exact e.div_const _

def tiny (R : ℝ) (n : ℕ) := R/(2*n)

def gridSide (r : ℕ) (n : ℕ+) (i : ℕ) : ℕ+ :=
  ⟨2*n.val + (2*i+1)*(2*r+1), by have := n.pos; omega⟩

def gridCopies (r : ℕ) (n : ℕ+) (i j : ℕ) : Shape :=
  ![gridSide r n i,gridSide r n j,⟨2*n.val,by have := n.pos; omega⟩]

lemma tiny_time (R : ℝ) (n : ℕ+) : 2*n.val*tiny R n = R := by
  have p := n.pos
  exact mul_div_cancel₀ _ (by positivity)

lemma grid_side (r : ℕ) (R : ℝ) (n : ℕ+) (i : ℕ) :
    (gridSide r n i).val * tiny R n = center r n i * R := by
  have p : (0:ℝ) < n.val := by exact_mod_cast n.pos
  change (↑(2*n.val + (2*i+1)*(2*r+1)):ℝ) * tiny R n = _
  unfold tiny center spacing width degree
  push_cast
  field_simp
  ring

lemma grid_limit (r : ℕ) (R S : ℝ) (n : ℕ+) (i j : ℕ) :
    Tendsto (replicateSides (gridCopies r n i j)) (base S (tiny R n))
      (shapeFilter S R (center r n i,center r n j)) := by
  apply replicate_limit
  intro k
  fin_cases k
  · exact (grid_side r R n i).symm
  · exact (grid_side r R n j).symm
  change R = (↑(2*n.val):ℝ)*tiny R n
  push_cast
  exact (tiny_time R n).symm

lemma half_limit (R S : ℝ) (n : ℕ+) :
    Tendsto (replicateSides (fun _ => n)) (base S (tiny R n)) (base S (1/2*R)) := by
  have u : 1/2*R = n.val*tiny R n := by linarith only [tiny_time R n]
  apply replicate_limit
  intro k
  fin_cases k <;> exact u

/-- All inequalities use the same bare spacing. Only the counts of links change. -/
def RawGrid (g : ℝ) (k : ℤ) (r : ℕ) (n : ℕ+) (D s : ℝ) (o : Mesh S) :=
  rawDrop g k r (replicateSides (fun _ => n) o) ≤ D ∧
  ∀ i < n.val, ∀ j < n.val,
    rawExterior g k r (replicateSides (gridCopies r n i j) o) ≤ s

theorem grid_readings (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    {n : ℕ+} {s : ℝ} (f : ∃ᶠ o in base S (tiny R n), RawGrid g k r n D s o) :
    cubeDrop (box P R) r ≤ D ∧ ∀ v ∈ testShapes r n, probExterior (box P R) r v ≤ s := by
  constructor
  · exact le_of_tendsto_of_frequently ((raw_drop_limit p a c b r).comp (half_limit R S n))
      (f.mono fun _ h => h.1)
  rintro ⟨x,y⟩ hv
  obtain ⟨hx,hy⟩ := mem_product.mp hv
  obtain ⟨u,v⟩ := positive_sides ((centers_net r n.pos).1 hv)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact le_of_tendsto_of_frequently
    ((raw_exterior_limit p a c b u v r).comp (grid_limit r R S n i j))
    (f.mono fun _ h => h.2 i (mem_range.mp hi) j (mem_range.mp hj))

theorem raw_grid_gap (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    {n : ℕ+} (j : 0 < r) (d : 0 ≤ D) (m : 0 < μ) (e : Budget r D M μ (spacing r n))
    (f : ∃ᶠ o in base S (tiny R n), RawGrid g k r n D (exp ((D-M)/2)) o)
    (z : ℝ) : Result (box (slide P z) R) r ∧
      ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  have h := actual_trace p a c 0
  rw [show slide P 0 = P by funext L; simp [slide]] at h
  obtain ⟨x,y⟩ := grid_readings p a c b f
  have w : startTest (box (slide P z) R) r 1 μ := by
    rw [shift_box]
    exact net_start h j m d x e (centers_net r n.pos) y _
  have t := actual_trace p a c z
  have v := (eventual_rank t j m w).result t
  exact ⟨v,Strip.plane_gap v⟩

variable {z B : ℝ} {d : ℕ}

lemma large_box (l : Uniform (box P R) z B) (c : 0 < R)
    (i : 1/2 ≤ t) (j : 1/2 ≤ x) (k : 1/2 ≤ y) :
    Tendsto (fun L => shifted (box P L) (-z*(L/R)^3) t x y) atTop (𝓝 B) := by
  have v : Tendsto (fun L : ℝ => L/R/2) atTop atTop :=
    (tendsto_id.atTop_div_const c).atTop_div_const (by norm_num)
  let A := max t (max x y)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop 0,v.eventually (l (2*A) ε e)] with L p h
  have q := div_pos p c
  have loc (u : ℝ) (a : 1/2 ≤ u) (b : u ≤ A) :
      u*(L/R) ∈ Set.Icc (L/R/2) (2*A*(L/R/2)) := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_right a q.le,
      mul_le_mul_of_nonneg_right b q.le]
  have w := h _ (loc t i (le_max_left ..))
    _ (loc x j ((le_max_left _ _).trans (le_max_right ..)))
    _ (loc y k ((le_max_right _ _).trans (le_max_right ..)))
  have id (u : ℝ) : u*(L/R)*R = u*L := by rw [mul_assoc,div_mul_cancel₀ _ c.ne']
  simp only [LimitRank.excess,box,id] at w
  rw [Real.dist_eq,shifted,show t*x*y*(-z*(L/R)^3) =
      -(z*(t*(L/R)*(x*(L/R))*(y*(L/R)))) by ring,← sub_eq_add_neg]
  exact w

lemma large_drop (l : Uniform (box P R) z B) (c : 0 < R) (r : ℕ) :
    Tendsto (fun L => cubeDrop (box P L) r) atTop
      (𝓝 ((width r)^2 * (8*B-B/(width r)^3))) := by
  have k : (1:ℝ)/2 ≤ width r := (by norm_num : (1:ℝ)/2 ≤ 1).trans (width_ge r)
  have v := large_box l c le_rfl le_rfl le_rfl
  have u := large_box l c k k k
  refine (((v.const_mul 8).sub (u.div_const ((width r)^3))).const_mul ((width r)^2)).congr ?_
  intro L
  rw [← drop_shift _ (-z*(L/R)^3),drop_formula]

lemma large_exterior (l : Uniform (box P R) z (log d)) (c : 0 < R)
    (p : 0 < d) (q : d ≤ r) (i : u ∈ shapeWindow r) :
    Tendsto (fun L => probExterior (box P L) r u) atTop (𝓝 0) := by
  let F := fun L => shifted (box P L) (-z*(L/R)^3)
  let W := fun m : ℕ => ((d:ℝ)⁻¹)^m * d
  have a := (half_side i.1).1
  have b := (half_side i.2).1
  have v := large_box l c (by norm_num : (1:ℝ)/2 ≤ 1) a b
  have f (m : ℕ) (j : 0 < m) : Tendsto (fun L => probMoment (F L) u m) atTop (𝓝 (W m)) := by
    have e : (1:ℝ) ≤ m := by exact_mod_cast j
    have s := large_box l c ((by norm_num : (1:ℝ)/2 ≤ 1).trans e) a b
    have w := (s.sub (v.const_mul (m:ℝ))).rexp
    rw [exp_sub,exp_nat_mul,exp_log (by exact_mod_cast p : (0:ℝ) < d)] at w
    rw [show W m = (d:ℝ)/d^m from by unfold W; rw [inv_pow,div_eq_mul_inv,mul_comm]]
    exact w
  have e : coefficient W (r+1) = 0 := by
    unfold W
    rw [scale_input,constant_vanish q,mul_zero]
  have w := newton_continuous (V:=fun L => probMoment (F L) u) (W:=W)
    r 1 one_pos (fun _ j _ => f _ j)
  have h : Tendsto (fun L => probExterior (F L) r u) atTop (𝓝 (coefficient W (r+1))) := by
    simp only [probExterior,coefficient]
    exact w.div_const _
  rw [e] at h
  exact h.congr fun L => prob_shift _ _ _ _

def dropCap (r : ℕ) := (width r)^2 * (8*log r) + 1

lemma dropCap_nonneg (j : 0 < r) : 0 ≤ dropCap r := by
  have a := log_nonneg (by exact_mod_cast j : (1:ℝ) ≤ r)
  unfold dropCap
  positivity

lemma dropCap_strict (p : 0 < d) (q : d ≤ r) :
    (width r)^2 * (8*log d-log d/(width r)^3) < dropCap r := by
  have l : (1:ℝ) ≤ d := by exact_mod_cast p
  have i := Real.log_le_log (one_pos.trans_le l) (Nat.cast_le.mpr q)
  have h := log_nonneg l
  have w := one_pos.trans_le (width_ge r)
  have e : 8*log d-log d/(width r)^3 ≤ 8*log r := by
    exact (sub_le_self _ (by positivity)).trans (by linarith only [i])
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg (width r))).trans_lt (lt_add_one _)

lemma grid_eventually (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    {n : ℕ+} {s : ℝ} (e : cubeDrop (box P R) r < D)
    (h : ∀ v ∈ testShapes r n, probExterior (box P R) r v < s) :
    ∀ᶠ o in base S (tiny R n), RawGrid g k r n D s o := by
  have x := ((raw_drop_limit p a c b r).comp (half_limit R S n)).eventually (gt_mem_nhds e)
  have y : ∀ᶠ o in base S (tiny R n), ∀ i ∈ range n.val, ∀ j ∈ range n.val,
      rawExterior g k r (replicateSides (gridCopies r n i j) o) ≤ s := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    have t : (center r n i,center r n j) ∈ testShapes r n :=
      mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩
    obtain ⟨u,v⟩ := positive_sides ((centers_net r n.pos).1 t)
    have l := (raw_exterior_limit p a c b u v r).comp (grid_limit r R S n i j)
    exact (l.eventually (gt_mem_nhds (h _ t))).mono fun _ f => le_of_lt f
  filter_upwards [x,y] with o ho hy
  exact ⟨le_of_lt ho,fun i hi j hj => hy _ (mem_range.mpr hi) _ (mem_range.mpr hj)⟩

/-- The cutoff is taken to zero after choosing the physical scale. -/
theorem result_grid (p : 0 < g) (a : Candidate g k P) (c : 0 < R) (b : 0 < S)
    (h : Result (box P R) r) (n : ℕ+) {s : ℝ} (v : 0 < s) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ o in base S (tiny L n), RawGrid g k r n (dropCap r) s o := by
  obtain ⟨z,d,μ,i,j,_,l,_⟩ := h
  have x := (large_drop l c r).eventually (gt_mem_nhds (dropCap_strict i j))
  have y : ∀ᶠ L : ℝ in atTop, ∀ u ∈ testShapes r n, probExterior (box P L) r u < s :=
    (eventually_all_finset _).mpr fun _ hu =>
      (large_exterior l c i j ((centers_net r n.pos).1 hu)).eventually (gt_mem_nhds v)
  filter_upwards [eventually_gt_atTop 0,x,y] with L m e f
  exact grid_eventually p a m b e f

def gridRate (r : ℕ) := dropCap r + overhead r + 1
def gridTolerance (r : ℕ) := exp ((dropCap r - gridRate r)/2)
def GridFits (r : ℕ) (n : ℕ+) :=
  ∃ μ, 0 < μ ∧ Budget r (dropCap r) (gridRate r) μ (spacing r n)

theorem grid_exists (j : 0 < r) : ∃ n : ℕ+, GridFits r n := by
  have v : dropCap r + overhead r < gridRate r := lt_add_one _
  obtain ⟨μ,m,n,p,e⟩ := budget_possible j (dropCap_nonneg j) v
  exact ⟨⟨n,p⟩,μ,m,e⟩

def GridPass (g : ℝ) (k : ℤ) (S : ℝ) (r : ℕ) (n : ℕ+) :=
  ∃ R : ℝ, 0 < R ∧ ∃ᶠ o in base S (tiny R n), RawGrid g k r n (dropCap r) (gridTolerance r) o

def GridLate (g : ℝ) (k : ℤ) (S : ℝ) (r : ℕ) (n : ℕ+) :=
  ∀ᶠ R : ℝ in atTop, ∀ᶠ o in base S (tiny R n), RawGrid g k r n (dropCap r) (gridTolerance r) o

variable {N : ℕ+}

theorem GridPass.result (p : 0 < g) (a : Candidate g k P) (b : 0 < S)
    (j : 0 < r) (v : GridFits r N) (f : GridPass g k S r N) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, Result (box (slide P z) R) r ∧
      ∃ ν, 0 < ν ∧ Strip.Reconstructs (box (slide P z) R) ν := by
  obtain ⟨R,c,h⟩ := f
  obtain ⟨μ,m,e⟩ := v
  exact ⟨R,c,raw_grid_gap p a c b j (dropCap_nonneg j) m e h⟩

theorem GridLate.pass (b : 0 < S) (f : GridLate g k S r N) : GridPass g k S r N := by
  obtain ⟨R,h,q⟩ := ((eventually_gt_atTop 0).and f).exists
  have v : 0 < tiny R N := div_pos h (mul_pos (by norm_num) (by exact_mod_cast N.pos))
  haveI := base_live b v
  exact ⟨R,h,q.frequently⟩

/-- The same finite family is sufficient at one scale and necessary at all
large scales. This characterizes the torus conclusion at a specified rank
ceiling. The reconstruction of physical fields still has separate inputs. -/
theorem fixed_grid_iff (p : 0 < g) (a : Candidate g k P) (b : 0 < S)
    (j : 0 < r) (v : GridFits r N) :
    (GridPass g k S r N ↔ ∃ R : ℝ, 0 < R ∧ Result (box P R) r) ∧
    (GridPass g k S r N ↔ GridLate g k S r N) := by
  have i : GridPass g k S r N → ∃ R : ℝ, 0 < R ∧ Result (box P R) r := by
    intro f
    obtain ⟨R,c,h⟩ := GridPass.result.{0} p a b j v f
    have q := (h 0).1
    rw [show slide P 0 = P by funext L; simp [slide]] at q
    exact ⟨R,c,q⟩
  have l : (∃ R : ℝ, 0 < R ∧ Result (box P R) r) → GridLate g k S r N := by
    rintro ⟨R,c,h⟩
    exact result_grid p a c b h N (exp_pos _)
  exact ⟨⟨i,fun e => (l e).pass b⟩,⟨fun f => l (i f),fun e => e.pass b⟩⟩

#print axioms replicate_length
#print axioms replicate_limit
#print axioms time_volume
#print axioms time_limit
#print axioms moment_cancel
#print axioms raw_moment_limit
#print axioms newton_continuous
#print axioms raw_exterior_limit
#print axioms tiny_time
#print axioms grid_side
#print axioms grid_limit
#print axioms half_limit
#print axioms grid_readings
#print axioms raw_grid_gap
#print axioms large_box
#print axioms large_drop
#print axioms large_exterior
#print axioms dropCap_nonneg
#print axioms dropCap_strict
#print axioms grid_eventually
#print axioms result_grid
#print axioms grid_exists
#print axioms GridPass.result
#print axioms GridLate.pass
#print axioms fixed_grid_iff

end YMCS.Five.Exterior.Slab
