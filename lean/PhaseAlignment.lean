import PotentialPhase
import RotatedLaurent
import TubeFrameLimit
import HodgeGauge

/-! # Coherent phases on the original connected Laurent cover
The normalization uses one common phase per member of the sequence.
The same constants normalize every compact chart and every tube radius. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily
open Leading Laurent Set ComplexGeometry Step2Flat
noncomputable section

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))

/-- The unrotated local coefficients of a parallel frame. -/
structure BasePhase (m : ℕ) where
  u : J → Y → ℂ
  unit : ∀ j x, ‖u j x‖ = 1
  relation : ∀ j l x, x ∈ O j → x ∈ O l →
    u l x = transition (F.edge (s m).q) j l x * u j x

variable {s} {m : ℕ}

theorem BasePhase.scaled (P : BasePhase s m) (j l : J) (x : Y)
    (hj : x ∈ O j) (hl : x ∈ O l) :
    b j m * (transition (F.edge (s m).q) j l x)⁻¹ * P.u l x = b j m * P.u j x := by
  have h : transition (F.edge (s m).q) j l x ≠ 0 :=
    norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  rw [P.relation j l x hj hl,← mul_assoc,mul_assoc (b j m),inv_mul_cancel₀ h,mul_one]

variable (s)
structure Turns (m : ℕ) where
  p : J → Y → ℝ
  d : Edges O ℝ
  closed : Cech.Closed d
  diff : ∀ j l x, x ∈ O j → x ∈ O l → Transition.value d j l x = p l x - p j x
  cls : onClass Y turn (classOf F.cover d closed) = classOf F.cover (F.edge (s m).q) (F.closed _)

namespace Turns

variable {s} (T : Turns s m)
def log (j : J) (x : Y) := HodgeGauge.factor * T.p j x

theorem exp (j : J) (x : Y) :
    Complex.exp (-T.log j x) = UedaEstimate.point (turn (T.p j x)) := by
  simpa only [sub_zero,neg_zero,Complex.exp_zero,mul_one] using
    (HodgeGauge.parallel_frame_turn 0 (T.p j x) (ℓj := 0) (ℓk := T.log j x)
      (by simp) rfl).symm

theorem constants (conn : ∀ j, IsConnected (O j : Set Y)) :
    ∃ c : J → ℂ, (∀ j, ‖c j‖ = 1) ∧ ∀ j l x, x ∈ O j → x ∈ O l →
      c l * Complex.exp (-T.log l x) = transition (F.edge (s m).q) j l x *
        (c j * Complex.exp (-T.log j x)) := by
  obtain ⟨c,hc,h⟩ := phase_of_turn_class F.cover conn (F.closed _) T.closed T.cls T.p T.diff
  refine ⟨c,hc,?_⟩
  intro j l x hj hl
  rw [T.exp,T.exp]
  exact h j l x hj hl

end Turns

/-- The class equals the one of the local real potentials. Their change of
normalization can vary along the sequence and across charts. -/
structure Alignment (k : ℕ) (T : ∀ n, Turns s (n+k)) where
  c : J → ℕ → ℂ
  unit : ∀ j n, ‖c j n‖ = 1
  phase : ∀ n, BasePhase s (n+k)
  formula : ∀ n j x, (phase n).u j x = c j n * Complex.exp (-(T n).log j x)
  normalized : ∀ j, Tendsto (fun n => b j (n+k) * c j n) atTop (𝓝 1)

variable {s b} {k : ℕ} (T : ∀ n, Turns s (n+k))

private theorem phase_ratio {a d u v t : ℂ} (ha : a ≠ 0)
    (he : d * Complex.exp (-v) = t * (a * Complex.exp (-u)))
    {j l : ℂ} (hj : j ≠ 0) :
    l * d / (j * a) = (j⁻¹ * t * l) * Complex.exp (v-u) := by
  have e := congrArg (fun z => z * Complex.exp v) he
  simp only [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one] at e
  rw [e,show -u + v = v-u by ring]
  field_simp

include hb in
theorem align [PreconnectedSpace Y] (conn : ∀ j, IsConnected (O j : Set Y))
    (ht : ∀ j x, x ∈ O j → Tendsto (fun n => (T n).log j x) atTop (𝓝 0))
    (ref : J) : Nonempty (Alignment s b k T) := by
  choose c hc he using fun n => (T n).constants conn
  let a := fun j n => b j (n+k) * c n j
  have ha (j n) : ‖a j n‖ = 1 := by rw [show a j n = _ * _ from rfl,norm_mul,(hb j).1,hc,one_mul]
  have cov : ∀ x, ∃ j, x ∈ O j := fun x => Opens.mem_iSup.mp (by rw [F.cover]; trivial)
  have hlim (j) : Tendsto (fun n => a j n / a ref n) atTop (𝓝 1) := by
    refine match_frames (fun i => (O i : Set Y)) (fun i => (O i : Set Y))
      (fun _ => Opens.isOpen _) (fun i => (conn i).1) cov cov a ha ?_ ref j
    intro i l x hi hl
    have hm : StrictMono (fun n : ℕ => n+k) := fun _ _ h => Nat.add_lt_add_right h k
    refine ⟨_,_,_,((hb i).transition_error (hb l) hi hl).comp hm.tendsto_atTop,
      ht i x hi,ht l x hl,Eventually.of_forall fun n => ?_⟩
    exact phase_ratio (norm_ne_zero_iff.mp ((hc n i).trans_ne one_ne_zero)) (he n i l x hi hl)
      (norm_ne_zero_iff.mp (((hb i).1 (n+k)).trans_ne one_ne_zero))
  let z := fun j n => c n j / a ref n
  have hz (j n) : ‖z j n‖ = 1 := by rw [show z j n = _ / _ from rfl,norm_div,hc,ha,div_one]
  refine ⟨z,hz,fun n => ⟨fun j x => z j n * Complex.exp (-(T n).log j x),?_,?_⟩,
    fun _ _ _ => rfl,?_⟩
  · intro i x
    rw [norm_mul,hz,(T n).exp,point_norm,one_mul]
  · intro i l x hi hl
    unfold z
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,he n i l x hi hl,mul_div_assoc]
  · intro j
    exact (hlim j).congr' (Eventually.of_forall fun n => mul_div_assoc _ _ _)

theorem Alignment.limit (A : Alignment s b k T)
    {j : J} {x : Y} (ht : Tendsto (fun n => (T n).log j x) atTop (𝓝 0)) :
    Tendsto (fun n => b j (n+k) * (A.phase n).u j x) atTop (𝓝 1) := by
  have h := (A.normalized j).mul ((Complex.continuous_exp.tendsto _).comp ht.neg)
  rw [neg_zero,Complex.exp_zero,mul_one] at h
  exact h.congr' (Eventually.of_forall fun n => by simp only [A.formula,mul_assoc,Function.comp_apply])

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.BasePhase.scaled
#print axioms KT3.LaurentFamily.Turns.constants
#print axioms KT3.LaurentFamily.align
#print axioms KT3.LaurentFamily.Alignment.limit
