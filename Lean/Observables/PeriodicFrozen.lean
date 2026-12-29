import LocalBoxes

/-!
# The clover thermodynamic limit exists at each mesh with a stable band
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

variable {T : RealTest S j W₀} {V₀ : α → Partial j}

open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim)
variable {w : Mesh 1} {P : Pattern m} {μ : ℝ} {a₀ b₀ t₀ : α → ℕ}

lemma word_box (w : Mesh 1) (l : ℕ) (c : Placed P r) (a b t : ℕ) :
    Corner.atBox (beta 1 w.a) l (Corner.Clover.word w l P) a b t = valueAt w l P a b t := by
  rw [valueAt,readAt,base_eq,Torus.moment,Corner.atBox,Corner.signed]
  refine congrArg (expectation (beta 1 w.a) (l:ℤ)) ?_
  exact funext (Corner.Clover.word_eval w l c)

theorem frozen (g : Thermodynamic (beta 1 w.a) l n μ) (P : Pattern m)
    (v : Corner.Comparable φ a₀ b₀ t₀) :
    Tendsto (fun j => valueAt w l P (a₀ j) (b₀ j) (t₀ j)) φ (𝓝 (thermodynamic w l P)) := by
  obtain ⟨_,c⟩ := (room_later P 0).exists
  obtain ⟨z,u⟩ := Corner.local_limit g (Corner.Clover.word_local w l c) (Corner.Clover.word_cont ..)
  have t := u.converges g.rate Corner.cubes
  have q := u.converges g.rate v
  simp only [word_box _ _ c,move_eq,id_eq] at t q
  rwa [thermodynamic,t.limUnder_eq]

lemma retile_eq (w : Mesh 1) (a : 2 ≤ n) :
    (retile w n).sides = dim n n n := by
  funext i
  apply Subtype.ext
  fin_cases i <;> exact (max_eq_right a).trans (ShortTrace.length_val (by omega : 0 < n)).symm

lemma retile_pattern (w : Mesh 1) (l : ℕ) (P : Pattern m) (a : 2 ≤ n) :
    recordAt l (retile w n) ⟨P.labels,fun _ _ => 0⟩ (fun j d => (P.pts j d:ℤ)) =
      valueAt w l P n n n := by
  rw [valueAt,readAt,base_eq,recordAt,retile_eq w a]
  simp only [Int.cast_natCast]
  rfl

#print axioms word_box
#print axioms frozen
#print axioms retile_eq
#print axioms retile_pattern

end YMCS.Marked.InfiniteBox.Periodic
