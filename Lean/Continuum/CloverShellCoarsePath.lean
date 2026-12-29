import CloverShellCoarseReach
/-! All-order smallness on variable intervals along arbitrary observation filters, allowing coincident time coordinates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {J : ι → ℕ} {v w : ι → Fin n → Index} {h l : ℕ} {θ : ℝ} {z : ℂ}

def pathSignal (o : ι → Mesh 1) (l : ℕ) (v w : ι → Fin n → Index) (p : Fin n → Label) (q : ι)
    (j : ℕ) := boxSignal (o q) l (v q) (w q) p (j+((o q).sides 2).val)

theorem path_flat {M : Mesh 1 → ℕ} (a : L ∈ sizes) (u : 0 < δ) (l : ℕ) (z : 0 < n)
    (p : Fin n → Label) (g : Tendsto o F (approach thermalNode L))
    (t : SparseScale L M (3*n) h)
    (e : ∀ᶠ q in F, RoomAt (2*blocks δ (o q)) (o q) (v q) (w q)) :
    FlatScale F (M ∘ o) h (pathSignal o l v w p) := by
  intro J b
  obtain ⟨C,_,y⟩ := signal_high a u l h z
  have r := (t.rate.comp g).const_mul C
  rw [mul_zero] at r
  refine squeeze_zero_norm' ?_ r
  filter_upwards [e,(stretch_limit g (path_small g t b)).eventually y] with q d f
  have k := f (v q) (w q) (stretch_room d (J q)) p
  rw [stretch_len,if_pos rfl,stretch_signal] at k
  unfold scaledDiff pathSignal
  rw [norm_mul,norm_pow,Complex.norm_natCast,← variation_offset,
    Nat.add_comm (J q) ((o q).sides 2).val]
  refine (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (M (o q):ℝ)^h)).trans_eq ?_
  change (M (o q):ℝ)^h*(C*(o q).a^h/(o q).a^(3*n)) = C*(((o q).a*M (o q))^h/(o q).a^(3*n))
  rw [mul_pow]
  ring
end Unpaired

end YMCS.Marked.Shell
end
