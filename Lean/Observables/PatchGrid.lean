import PatchPair

/-!
# A single moving-anchor family for the entire clover test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}


structure Window (p : Setup l τ k) (a : ℝ) where
  M : Shape
  N : Shape
  Y : Field (Cells.fine l M) → ℝ
  F : ℝ
  T : Field N → Field (Cells.fine l M)
  d : ℕ
  lift : Arc p Y (l.val*F) T d
  stop : a*l.val^d ≤ l.val*F
  pos : 0 < F
  location : Axis → ℝ

def Window.site (z : Window p a₀) (M : Shape) : Site M :=
  address M (fun _ : Fin 1 => z.location) 0

def stepSize (l : ℕ+) (d : ℕ) : ℝ := ((Real.sqrt l.val)⁻¹)^d

lemma step_pos (l : ℕ+) (d : ℕ) : 0 < stepSize l d := by unfold stepSize;positivity

lemma step_sq (l : ℕ+) (d : ℕ) : stepSize l d ^ 2 = ((l.val:ℝ)^d)⁻¹ := by
  unfold stepSize
  rw [← pow_mul,mul_comm d 2,pow_mul,inv_pow,Real.sq_sqrt (by positivity),inv_pow]

lemma step_le (l : ℕ+) (d : ℕ) : stepSize l d ≤ 1 := by
  have g : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  have h : 1 ≤ Real.sqrt l.val := by
    simpa using Real.sqrt_le_sqrt g
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)

lemma step_limit (h : 4 ≤ l.val) (d : ℕ) : stepSize l d ≤ (1/2:ℝ)^d := by
  have e : (2:ℝ) ≤ Real.sqrt l.val :=
    Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast h)
  rw [stepSize,one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) e) _

def trials (p : Setup l τ k) (a : ℝ) (h : 4 ≤ l.val) : Family p (Window p a) where
  along := comap Window.d atTop
  grid z := z.N
  base z := z.site z.N
  t z := stepSize l z.d
  pos z := step_pos l z.d
  small z := step_le l z.d
  tends := by
    have g : Tendsto (Window.d (p:=p) (a:=a)) (comap Window.d atTop) atTop :=
      tendsto_comap
    exact squeeze_zero (fun z => (step_pos l z.d).le)
      (fun z => step_limit h z.d)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp g)

def fineMark (p : Setup l τ k) (a : ℝ) : Points (nextGrid l (Window.M (p:=p) (a:=a))) :=
  fun z => z.site (Cells.fine l z.M)

lemma mark_parent (z : Window p a₀) :
    parentAt l (fineMark p a₀) z = z.site z.M :=
  address_parent l z.M (fun _ : Fin 1 => z.location) 0

#print axioms step_pos
#print axioms step_sq
#print axioms step_le
#print axioms step_limit
#print axioms mark_parent

end YMCS.Marked.XJ.Match.Compatible.LocalLift
