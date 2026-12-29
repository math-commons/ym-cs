import GaugeLattice
open MeasureTheory Matrix
noncomputable section
namespace YMCS.Torus
variable {N : Shape}
/-! Oriented clover leaves, the six observable components and the
reference subtraction, all on the compact regulator. -/

/-- Step backwards along direction i or stay at x. -/
def back (x : Site N) (i : Axis) (s : Bool) : Site N :=
  if s then x - Pi.single i 1 else x

def path (U : Field N) (x : Site N) (i : Axis) (s : Bool) : SU :=
  if s then (U (back x i s, i))⁻¹ else 1

theorem path_rotated (g : Frames N) (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    path (rotate g U) x i s = g x * path U x i s * (g (back x i s))⁻¹ := by
  cases s <;> simp [path,back,rotate,step,_root_.mul_inv_rev,mul_assoc]

/-- For the doubly shifted face the path runs backwards in j, then i.
This is the reverse of the first two links of that positive plaquette. -/
def leaf (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) : SU :=
  let y := back x j t
  let z := back y i s
  let p := path U x j t * path U y i s
  p * face U z i j * p⁻¹

theorem leaf_rotated (g : Frames N) (U : Field N) (x : Site N)
    (i j : Axis) (s t : Bool) :
    leaf (rotate g U) x i j s t = g x * leaf U x i j s t * (g x)⁻¹ := by
  simp only [leaf,face_rotated,path_rotated]
  group

def leafSine (p : SU) : Block := p.val - (p⁻¹).val

theorem sine_rotated (g p : SU) :
    leafSine (g*p*g⁻¹) = g.val * leafSine p * (g⁻¹).val := by
  unfold leafSine
  rw [show (g*p*g⁻¹)⁻¹ = g*p⁻¹*g⁻¹ by group, Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem sine_traceless (p : SU) : (leafSine p).trace = 0 := by
  rw [leafSine,trace_sub, show (p⁻¹).val = p.valᴴ by rfl,
    trace_conjTranspose,real_trace,sub_self]

def clover (U : Field N) (x : Site N) (i : Axis) : Block :=
  (8 * Complex.I)⁻¹ • ∑ s : Bool, ∑ t : Bool, leafSine (leaf U x (i+1) (i+2) s t)

theorem clover_rotated (g : Frames N) (U : Field N) (x : Site N) (i : Axis) :
    clover (rotate g U) x i = (g x).val * clover U x i * (g x)⁻¹.val := by
  simp only [clover,leaf_rotated,sine_rotated,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]

theorem clover_traceless (U : Field N) (x : Site N) (i : Axis) :
    (clover U x i).trace = 0 := by
  simp [clover,sine_traceless]

theorem clover_selfadjoint (U : Field N) (x : Site N) (i : Axis) :
    (clover U x i)ᴴ = clover U x i := by
  have e (p : SU) : (leafSine p)ᴴ = -leafSine p := by
    unfold leafSine
    rw [conjTranspose_sub,show (p⁻¹).val = p.valᴴ by rfl,
      conjTranspose_conjTranspose,neg_sub]
  simp [clover,e]

abbrev Label := {p : Axis × Axis // p.1 ≤ p.2}

def Y (β : ℝ) (U : Field N) (x : Site N) (p : Label) : ℂ :=
  (β:ℂ)/2 * (clover U x p.val.1 * clover U x p.val.2).trace

theorem Y_rotated (g : Frames N) (U : Field N) (β : ℝ) (x : Site N) (p : Label) :
    Y β (rotate g U) x p = Y β U x p := by
  have eq (s : SU) (A B : Block) : (s.val * A * (s⁻¹).val) * (s.val * B * (s⁻¹).val) =
      s.val * (A * B) * (s⁻¹).val := by
    simp only [mul_assoc]
    rw [← mul_assoc (s⁻¹).val s.val, inv_mul, one_mul]
  rw [Y,Y,clover_rotated,clover_rotated,eq,conjugated_trace]

theorem Y_real (β : ℝ) (U : Field N) (x : Site N) (p : Label) :
    star (Y β U x p) = Y β U x p := by
  unfold Y
  rw [star_mul',← trace_conjTranspose,conjTranspose_mul,
    clover_selfadjoint,clover_selfadjoint,trace_mul_comm]
  simp

theorem path_continuous (x : Site N) (i : Axis) (s : Bool) :
    Continuous (fun U : Field N => path U x i s) := by
  cases s <;> simp only [path, Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem leaf_continuous (x : Site N) (i j : Axis) (s t : Bool) :
    Continuous (fun U : Field N => leaf U x i j s t) :=
  (((path_continuous x j t).mul (path_continuous (back x j t) i s)).mul
    (face_continuous _ _ _)).mul
      ((path_continuous x j t).mul (path_continuous (back x j t) i s)).inv

theorem clover_continuous (x : Site N) (i : Axis) :
    Continuous (fun U : Field N => clover U x i) := by
  suffices h : Continuous (fun U : Field N => ∑ s, ∑ t, leafSine (leaf U x (i+1) (i+2) s t)) from
    (continuous_const (y := (8 * Complex.I)⁻¹)).smul h
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro t _
  have h := leaf_continuous x (i+1) (i+2) s t
  exact h.subtype_val.sub h.inv.subtype_val

theorem Y_continuous (β : ℝ) (x : Site N) (p : Label) :
    Continuous (fun U : Field N => Y β U x p) :=
  continuous_const.mul ((clover_continuous _ _).matrix_mul (clover_continuous _ _)).matrix_trace

def expectation (β : ℝ) (k : ℤ) (f : Field N → ℂ) :=
  (∫ U, density β k U * f U ∂prior N) / Z N β k

def cube (m : ℕ+) : Shape := fun _ => m

def center (β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) :=
  expectation β k (fun U : Field (cube m) => Y β U 0 p)

def Q (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :=
  (Y β U x p - center β k m p) / (a:ℂ)^3

theorem Q_rotated (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N)
    (g : Frames N) (U : Field N) :
    Q a β k m p x (rotate g U) = Q a β k m p x U := by
  rw [Q,Q,Y_rotated]

def moment (a β : ℝ) (k : ℤ) (m : ℕ+) {n : ℕ} (p : Fin n → Label) (x : Fin n → Site N) :=
  expectation β k fun U => ∏ i, Q a β k m (p i) (x i) U

theorem moment_integrable (a β : ℝ) (k : ℤ) (m : ℕ+) {n : ℕ} (p : Fin n → Label)
    (x : Fin n → Site N) :
    Integrable (fun U => density β k U * ∏ i, Q a β k m (p i) (x i) U) (prior N) := by
  refine Continuous.integrable_of_hasCompactSupport
    ((density_continuous β k).mul (continuous_finsetProd _ ?_)) (.of_compactSpace _)
  intro i _
  exact ((Y_continuous β (x i) (p i)).sub continuous_const).div_const _

theorem centered (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label)
    (hz : Z (cube m) β k ≠ 0) :
    expectation β k (Q (N := cube m) a β k m p 0) = 0 := by
  have h : Integrable (fun U : Field (cube m) => density β k U * Y β U 0 p)
      (prior (cube m)) :=
    ((density_continuous _ _).mul (Y_continuous β 0 _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold expectation Q
  simp_rw [← mul_div_assoc,mul_sub]
  rw [integral_div, integral_sub h ((density_integrable _ _).mul_const _),
    integral_mul_const]
  unfold center expectation
  rw [show (∫ U, density β k U ∂prior (cube m)) = Z (cube m) β k from rfl,
    mul_div_cancel₀ _ hz,sub_self,zero_div,zero_div]

end YMCS.Torus
end
