import PeakBallPrice
/-!
# One fixed force neighborhood controls both applications
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}

omit [Fintype α] in
lemma Residual.raw (f : Residual T₀ F o h 122 G) (hh : 0 < h) (hg : 0 ≤ G) (hr : r ≤ 1) :
    Residual T₀ F o h (2*(61*r)) (2*G) := by
  intro i x hx
  exact (f i x (by linarith)).trans (by nlinarith)

omit [Fintype α] in
lemma Residual.shifted (f : Residual T₀ F o h 122 G) (rows : ∀ i, Row (T₀ i) h K)
    (hh : 0 < h) (hr : 0 < r) (hi : r ≤ 1) (e : Hops h (6*r^2) y) :
    Residual T₀ (jumped y F) o h (2*(21*r)) (2*G) := by
  intro i x hx
  rw [(rows i).commutes,jump]
  have z := e.distance (radius_radial hh o) x
  refine (norm_sub_le _ _).trans ((add_le_add (f i (x+y) ?_)
    (f i x (by linarith only [hx,hi]))).trans_eq (by ring))
  nlinarith only [z,hx,hi,hr]

omit [Fintype α] in
theorem Elliptic.interior (op₀ : Elliptic T₀ h E) (rows : ∀ i, Row (T₀ i) h K)
    (hh : 0 < h) (he : 0 ≤ E) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (size : ∀ i x, ‖F i x‖ ≤ 1) (eqs : Residual T₀ F o h 122 G) :
    Interior F o h (interiorCost E K G) := by
  constructor
  · intro r hr hi i j
    have rp := hh.trans_le hr
    have e (k : Axis) : localNorm h o (2*(61*r)+2*r) (F k) ≤ 8000*r*√r := by
      simpa using local_volume hh hr (R:=2*(61*r)+2*r) (by linarith) (by linarith)
        zero_le_one (w:=F k) (o:=o) (fun x _ => size k x)
    refine (op₀.cutoff rows hh hr (by linarith : r ≤ 61*r) le_rfl hk (by positivity)
      (fun k x => (size k x).trans (by norm_num)) (eqs.raw hh hg hi) e
      (by linarith : 60*r+h ≤ 61*r) i j).trans (raw_price hh hr hi he hk hg)
  intro r rp small hi y hy b local₀ i j
  have hr : h ≤ r := by nlinarith
  have e (k : Axis) : localNorm h o (2*(21*r)+2*r) (jumped y F k) ≤ b :=
    (local_order hh o (by linarith) _).trans (local₀ k)
  have bp := (local_nonneg hh _ _ _).trans (local₀ 0)
  have bd (k : Axis) (x : Site M) : ‖jumped y F k x‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (size k (x+y)) (size k x)).trans_eq (by norm_num))
  exact (op₀.cutoff rows hh hr (by linarith : r ≤ 21*r) (by linarith) hk (by positivity)
    bd (eqs.shifted rows hh rp hi hy) e (by linarith : 20*r+h ≤ 21*r) i j).trans
      (shifted_price rp hh small bp he hk hg)

#print axioms Residual.shifted
#print axioms Elliptic.interior

end YMCS.Peak.Lattice
