import LaurentParallelPatch
import RotatedLaurent

/-! # Local Laurent expressions for the normalized example -/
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
    (m : ℕ) {d : ℕ}

/-- Holomorphy of the base coordinates is independent of the Laurent coefficients. -/
def HolBase (A : ComplexGeometry.Atlas Y) (f : PolydiscSpace d → Y) (z : PolydiscSpace d) : Prop :=
  ∃ a : ComplexGeometry.Chart Y, A.Admits a ∧ f z ∈ a.e.source ∧
    (∀ᶠ w in 𝓝 z, f w ∈ a.e.source) ∧ AnalyticAt ℂ (a.e ∘ f) z

theorem HolBase.pull {f : PolydiscSpace d → Y} {z : PolydiscSpace d}
    (h : HolBase A f z) {g : Y → ℂ} (hg : A.Good g (f z)) :
    AnalyticAt ℂ (g ∘ f) z := by
  obtain ⟨a,ha,hz,hs,hf⟩ := h
  have h' : AnalyticAt ℂ (g ∘ a.e.symm) ((a.e ∘ f) z) :=
    (Atlas.good_iff ha hz).mp hg
  apply (h'.comp hf).congr
  filter_upwards [hs] with w hw
  exact congrArg g (a.e.left_inv hw)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α β : E → Form E 1} {p : ℕ}

/-- One adapted chart for the actual family. The original, unscaled overlap
identity is imposed on the punctured neighbourhood in all variables. -/
structure AdaptedLaurent (F : LaurentFamily A O Q) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  V : Set E
  ho : IsOpen U
  conn : IsPreconnected U
  nonempty : U.Nonempty
  hv : IsOpen V
  sub : V ⊆ U
  dense : U ⊆ closure V
  k : J
  origin : Y
  mem : origin ∈ O k
  active : Finset J
  χ : J → E → ℝ
  weight : ∀ j ∈ active, ContDiffOn ℝ ∞ (χ j) U
  partition : ∀ y ∈ V, ∑ j ∈ active, χ j y = 1
  n : ℕ
  z : E → PolydiscSpace n
  smoothz : ContDiffOn ℝ ∞ z U
  base : J → PolydiscSpace n → Y
  baseHol : ∀ j ∈ active, ∀ y ∈ V, HolBase A (base j) (z y)
  maps : ∀ j ∈ active, ∀ y ∈ V, base j (z y) ∈ O j
  w : J → PolydiscSpace n → ℂ
  eqn : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (w j) (z y)
  away : ∀ j, ∀ y ∈ V, w j (z y) ≠ 0
  ratio : J → PolydiscSpace n → ℂ
  ratioHol : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (ratio j) (z y)
  ratioEq : ∀ j, ∀ y ∈ V, w j (z y) = ratio j (z y) * w k (z y)
  R : Q → J → PolydiscSpace n → ℂ
  quotientHol : ∀ q j, j ∈ active → ∀ y ∈ U, AnalyticAt ℂ (R q j) (z y)
  glue : ∀ q j, j ∈ active → ∀ y ∈ V,
    transition (F.edge q) j k origin *
        value (F.cap q) (F.coeff q) k (base k (z y)) (w k (z y)) -
      value (F.cap q) (F.coeff q) j (base j (z y)) (w j (z y)) =
      w j (z y) * R q j (z y)

namespace AdaptedLaurent
variable (D : AdaptedLaurent F E)

def localGauge (hb : ∀ j, LocalRate s j (b j)) (m : ℕ)
    (T : TubeFrame D.U α β) : LocalGauge D.U α β J D.k where
  T := T
  b j := b j m
  phase j := (hb j).1 m
  t j := transition (F.edge (s m).q) j D.k D.origin
  unit _ := point_norm _
  self := transition_self (F.closed _) D.k D.mem

/-- A single adapted local numerator is used for all terms in the partition. -/
structure Numerator (β : E → Form E 1) (p : ℕ) where
  N : E → Form E p
  smooth : ContDiffOn ℝ ∞ N D.U
  closed : ∀ y ∈ D.V, covariant β N y = 0
  maximal : ∀ y ∈ D.V, FullDegree (List.ofFn (chartOne (fderiv ℝ D.z y))) (N y)

def patch (hb : ∀ j, LocalRate s j (b j)) (m : ℕ)
    (T : TubeFrame D.U α β) (N : D.Numerator β p) : LaurentParallelPatch α p where
  J := J
  s := D.active
  k := D.k
  U := D.U
  V := D.V
  ho := D.ho
  conn := D.conn
  nonempty := D.nonempty
  hv := D.hv
  sub := D.sub
  dense := D.dense
  χ := D.χ
  weight := D.weight
  partition := D.partition
  β := β
  gauge := D.localGauge s b hb m T
  n := D.n
  z := D.z
  smoothz := D.smoothz
  N := N.N
  smoothN := N.smooth
  closedN := N.closed
  maximal := N.maximal
  m := F.cap (s m).q
  f j l := (s m).data.f l j ∘ D.base j
  w := D.w
  coeff j hj l hl y hy := (D.baseHol j hj y hy).pull
    ((s m).data.hol l hl j _ (D.maps j hj y hy))
  eqn := D.eqn
  away := D.away
  ratio := D.ratio
  ratioHol := D.ratioHol
  ratioEq := D.ratioEq
  R j z := (s m).factor * D.R (s m).q j z
  quotientHol j hj y hy := analyticAt_const.mul (D.quotientHol (s m).q j hj y hy)
  glue := by
    intro j hj y hy
    let q := (s m).q
    change transition (F.edge q) j D.k D.origin *
        value (F.cap q) (s m).data.f D.k (D.base D.k (D.z y)) (D.w D.k (D.z y)) -
      value (F.cap q) (s m).data.f j (D.base j (D.z y)) (D.w j (D.z y)) = _
    rw [(s m).scaled,value_scale,value_scale,mul_left_comm,
      ← mul_sub,D.glue q j hj y hy,mul_left_comm]

theorem patch_q (T : TubeFrame D.U α β) (N : D.Numerator β p) (j : J) (y : E) :
    (D.patch s b hb m T N).q j y =
      rotatedQ s (b j) j m (D.base j (D.z y)) (D.w j (D.z y)) := rfl

theorem patch_r (T : TubeFrame D.U α β) (N : D.Numerator β p) (j : J) (y : E) :
    (D.patch s b hb m T N).r j y =
      (b j m)⁻¹ * ((s m).factor * D.R (s m).q j (D.z y)) := rfl

end AdaptedLaurent
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.HolBase.pull
#print axioms KT3.LaurentFamily.AdaptedLaurent.localGauge
#print axioms KT3.LaurentFamily.AdaptedLaurent.patch
#print axioms KT3.LaurentFamily.AdaptedLaurent.patch_q
#print axioms KT3.LaurentFamily.AdaptedLaurent.patch_r
