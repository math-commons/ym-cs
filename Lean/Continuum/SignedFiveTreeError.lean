import SignedFiveRawError
import SignedFiveSlopeIdentity
/-! The number of primitive moments needed at a site is independent of the lattice volume. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

def AccurateLaw (d : ℕ) (C ε : ℝ) (J J₀ : (Field N → ℂ) → ℂ) :=
  ∀ m ≤ d, ∀ F, LocalWord m F → RawError C ε (J F) (J₀ F)

def markCharge (C : ℝ) := 2*C*C + C

def rawCharge (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => rawCharge C n + 2*C*rawCharge C n

def slopeCharge (C : ℝ) : ℕ → ℝ
  | 0 => markCharge C
  | n+1 => slopeCharge C n + (2*markCharge C*rawCharge C n + 2*C*slopeCharge C n)

lemma AccurateLaw.site (a : AccurateLaw d C ε J J₀) (h₀ : LocalWord m F) (e : m+1 ≤ d) (y : Site N) :
    RawError (markCharge C) ε (siteDrive J y F) (siteDrive J₀ y F) :=
  ((a m (by omega) _ h₀).mul (a 1 (by omega) _ (one_site_energy y))).sub
    (a _ e _ (h₀.charge y))

lemma AccurateLaw.tree (a : AccurateLaw d C ε J J₀) (w : Wide N)
    (h₀ : LocalWord m F) (e : m+l.length+1 ≤ d) (y : Site N) :
    RawError (rawCharge C l.length) ε (rawTree J x p l F) (rawTree J₀ x p l F) ∧
    RawError (slopeCharge C l.length) ε (slopeTree J x p y l F) (slopeTree J₀ x p y l F) := by
  induction l generalizing m F with
  | nil => exact ⟨a _ (by simp at e; omega) _ h₀,a.site h₀ e y⟩
  | cons i l ih =>
    rw [List.length_cons] at e
    obtain ⟨b₁,b₂⟩ := ih (h₀.clover w (x i) (p i)) (by omega)
    obtain ⟨g₁,g₂⟩ := ih h₀ (by omega)
    have z := base_word w (x i) (p i)
    have m₀ := a 1 (by omega) _ z
    exact ⟨b₁.sub (m₀.mul g₁),b₂.sub (((a.site z (by omega) y).mul g₁).add (m₀.mul g₂))⟩

lemma Reliable.accurate (a : Reliable k R) (v : L ∈ sizes) (h₀ : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      AccurateLaw d C (q.a^(j+1)) (filteredLaw (beta 1 q.a) k (R q))
        (Torus.expectation (beta 1 q.a) k) := by
  obtain ⟨B,b₀,u₁⟩ := a.ready v h₀
  refine ⟨B+1,by linarith,fun j => ?_⟩
  filter_upwards [u₁ j,(spacing L).eventually (gt_mem_nhds zero_lt_one)] with q h e m g F f₀
  obtain ⟨x,A,z₁,rfl⟩ := f₀.pad g
  exact ⟨(h x).bound (pow_le_one₀ q.pos.le e.le) z₁,
    (h x).raw _ z₁ |>.trans (by linarith),((h x).close _ z₁).trans
    (le_mul_of_one_le_left (pow_nonneg q.pos.le _) (by linarith))⟩

end YMCS.Marked.Shell.LocalPhase
end
