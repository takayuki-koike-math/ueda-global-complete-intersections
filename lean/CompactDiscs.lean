import GeneralCounter

/-!
# Common transverse radii from compactness

Use the closure of each mixed region and a common set of coordinate changes.
The order, the edge class, and the coefficients may all vary independently.
The compactness argument is performed on the base and never on those data.
-/

open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion

namespace KT3
open Leading
open KT3.PrincipalPart Metric ANNS.ChapterIII.FiberExpansion.Laurent
noncomputable section

variable {Y : TopCat.{0}} {I Q : Type} {U : I → Opens Y}
    {A : ComplexGeometry.Atlas Y} {a N : Edges U Torus}
    {ν : ℕ} {f : ℕ → I → Y → ℂ} {j k : I} {p : Y}

variable {V : I → Set Y}

namespace Leading

/-- A transverse map to the complex atlas, expressed at one point in an
ordinary Euclidean chart. -/
def BaseAnalyticAt (A : ComplexGeometry.Atlas Y) (b : ℂ → Y) (w : ℂ) : Prop :=
  ContinuousAt b w ∧ AnalyticAt ℂ ((A.chart (b w)).e ∘ b) w

theorem BaseAnalyticAt.pull {b : ℂ → Y} {w : ℂ} {g : Y → ℂ}
    (hb : BaseAnalyticAt A b w) (hg : A.Good g (b w)) :
    AnalyticAt ℂ (g ∘ b) w := by
  let e := (A.chart (b w)).e
  change AnalyticAt ℂ (g ∘ e.symm) (e (b w)) at hg
  have h := hg.comp (f := e ∘ b) hb.2
  apply h.congr
  filter_upwards [hb.1.tendsto.eventually (e.open_source.eventually_mem (A.mem (b w)))] with z hz
  simp only [Function.comp_apply, e.left_inv hz]

/-- A tube around a compact set of centers. The given local property
need not hold at a fixed radius in advance. -/
theorem compact_tube {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (P : X → ℂ → Prop)
    (h : ∀ p ∈ K, ∀ᶠ z : X × ℂ in 𝓝 (p, 0), P z.1 z.2) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ p ∈ K, P p w := by
  let S := {z : X × ℂ | P z.1 z.2}
  have hi : K ×ˢ ({0} : Set ℂ) ⊆ interior S := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    change w = 0 at hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h p hp)
  obtain ⟨_, W, _, ho, hu, hw, hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hi
  filter_upwards [ho.mem_nhds (hw rfl)] with w hw'
  intro p hp
  exact interior_subset (hsub (show (p, w) ∈ _ from ⟨hu hp, hw'⟩))

/-- Coordinate changes must extend past the closure of the mixed region.
Only continuity at its central slice and local fiberwise analyticity are used.
The gluing estimates themselves are required only on genuine overlaps. -/
structure CompactChanges (A : ComplexGeometry.Atlas Y) (U : I → Opens Y)
    (V : I → Set Y) where
  base : I → I → Y → ℂ → Y
  L : I → I → Y → ℂ → ℂ
  inner : ∀ k, closure (V k) ⊆ (U k : Set Y)
  base_cont : ∀ j k p, p ∈ closure ((U j : Set Y) ∩ V k) →
    ContinuousAt (fun z : Y × ℂ => base j k z.1 z.2) (p, 0)
  ratio_cont : ∀ j k p, p ∈ closure ((U j : Set Y) ∩ V k) →
    ContinuousAt (fun z : Y × ℂ => L j k z.1 z.2) (p, 0)
  analytic : ∀ j k p, p ∈ closure ((U j : Set Y) ∩ V k) →
    ∀ᶠ z : Y × ℂ in 𝓝 (p, 0), BaseAnalyticAt A (base j k z.1) z.2 ∧
      AnalyticAt ℂ (fun w => w * L j k z.1 w) z.2

namespace CompactChanges

variable (C : CompactChanges A U V)

/-- A geometric overlap may be specified as a germ. Representatives for
different Laurent polynomials only need to agree near the center. -/
def Aligned (a N : Edges U Torus) (ν : ℕ) (f : ℕ → I → Y → ℂ) : Prop :=
  ∀ j k p, p ∈ U j → p ∈ V k →
    ∃ D : GeometricOverlap a N ν f j k p,
      D.base =ᶠ[𝓝 0] C.base j k p ∧ D.L =ᶠ[𝓝 0] C.L j k p

/-- Replace the representatives without making the radius of the gluing
estimate uniform. -/
def representative (D : GeometricOverlap a N ν f j k p)
    (hb : D.base =ᶠ[𝓝 0] C.base j k p) (hl : D.L =ᶠ[𝓝 0] C.L j k p) :
    GeometricOverlap a N ν f j k p where
  base := C.base j k p
  L := C.L j k p
  base_zero := hb.self_of_nhds.symm.trans D.base_zero
  base_cont := D.base_cont.congr hb
  normal := hl.self_of_nhds.symm.trans D.normal
  ratio_cont := D.ratio_cont.congr hl
  glue := by
    refine D.glue.congr' ?_ EventuallyEq.rfl
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds]
      with w hw hw'
    simp only [hw, hw']

/-- The unit norm on the closure is a consequence of the transitions on
the actual mixed overlap. No transition value at a boundary point is used. -/
theorem center [T2Space Y] (h : C.Aligned a N ν f)
    (hp : p ∈ closure ((U j : Set Y) ∩ V k)) :
    C.base j k p 0 = p ∧ ‖C.L j k p 0‖ = 1 := by
  let S := (U j : Set Y) ∩ V k
  let := mem_closure_iff_nhdsWithin_neBot.mp hp
  have ht : Tendsto (fun x : Y => (x, (0 : ℂ))) (𝓝[S] p) (𝓝 (p, 0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  constructor
  · apply tendsto_nhds_unique_of_eventuallyEq ((C.base_cont j k p hp).tendsto.comp ht)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨D, hb, _⟩ := h j k x hx.1 hx.2
    exact hb.self_of_nhds.symm.trans D.base_zero
  · apply tendsto_nhds_unique_of_eventuallyEq
      ((C.ratio_cont j k p hp).tendsto.comp ht).norm tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨D, _, hl⟩ := h j k x hx.1 hx.2
    change ‖C.L j k x 0‖ = 1
    rw [← hl.self_of_nhds, D.normal, norm_inv, transition, point_norm, inv_one]

/-- Geometry on an axis segment, independent of all coefficients. -/
def Regular (j k : I) (p : Y) (w : ℂ) : Prop :=
  C.base j k p w ∈ U k ∧ 1 / 2 < ‖C.L j k p w‖ ∧
  BaseAnalyticAt A (C.base j k p) w ∧ AnalyticAt ℂ (fun z => z * C.L j k p z) w

theorem radius [T2Space Y] [CompactSpace Y] [Finite I] (h : C.Aligned a N ν f) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ closedBall (0 : ℂ) R, ∀ j k p,
      p ∈ closure ((U j : Set Y) ∩ V k) → C.Regular j k p w := by
  let S := {w : ℂ | ∀ j k p, p ∈ closure ((U j : Set Y) ∩ V k) → C.Regular j k p w}
  have hS : S ∈ 𝓝 (0 : ℂ) := by
    change ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j k p, p ∈ closure ((U j : Set Y) ∩ V k) → C.Regular j k p w
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro b
    apply compact_tube isClosed_closure.isCompact (C.Regular i b)
    intro x hx
    obtain ⟨he, hu⟩ := C.center h hx
    have hm : C.base i b x 0 ∈ U b := by
      rw [he]
      exact C.inner b (closure_mono Set.inter_subset_right hx)
    have hpos : (1 : ℝ) / 2 < ‖C.L i b x 0‖ := by
      rw [hu]
      exact half_lt_self zero_lt_one
    filter_upwards [(C.base_cont i b x hx).tendsto.eventually ((U b).isOpen.eventually_mem hm),
      (C.ratio_cont i b x hx).tendsto.norm.eventually (lt_mem_nhds hpos),
      C.analytic i b x hx] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩

  exact (Metric.nhds_basis_closedBall (x := (0 : ℂ))).mem_iff.mp hS

/-- Build the mixed discs for any test radius up to half the transverse radius.
The regularity of each coefficient along the second chart follows from `Hol`. -/
theorem discs {R ρ : ℝ}
    (hR : ∀ w ∈ closedBall (0 : ℂ) R, ∀ j k p,
      p ∈ closure ((U j : Set Y) ∩ V k) → C.Regular j k p w)
    (hρ : ρ ≤ R / 2) (h : C.Aligned a N ν f)
    (hol : ∀ l ≤ ν, Hol A U (f l)) : MixedDiscs a N ν f V R ρ := by
  intro i b x hi hb
  obtain ⟨D, hb', hl⟩ := h i b x hi hb
  have reg (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) : C.Regular i b x w :=
    hR w hw i b x (subset_closure ⟨hi, hb⟩)
  refine ⟨⟨C.representative D hb' hl, fun w hw => (reg w hw).1,
    fun w hw => (reg w hw).2.2.2, ?_, ?_, ?_⟩⟩
  · intro w hw hn
    exact mul_ne_zero hn (norm_pos_iff.mp ((half_pos zero_lt_one).trans (reg w hw).2.1))
  · intro l hle w hw
    exact (reg w hw).2.2.1.pull (hol l hle b _ (reg w hw).1)
  · intro w hw
    have he := mem_sphere_zero_iff_norm.mp hw
    have hL := (reg w (sphere_subset_closedBall hw)).2.1
    change ρ ≤ ‖w * C.L i b x w‖
    rw [← he, div_eq_mul_one_div] at hρ
    rw [norm_mul]
    exact hρ.trans (mul_le_mul_of_nonneg_left hL.le (norm_nonneg _))

/-- The family of Laurent data need not be compact, or even countable.
The fixed geometry gives one pair of radii simultaneously. -/
theorem uniform [T2Space Y] [CompactSpace Y] [Finite I]
    (edge : Q → Edges U Torus) (cap : Q → ℕ) (coeff : Q → ℕ → I → Y → ℂ)
    (hol : ∀ q l, l ≤ cap q → Hol A U (coeff q l))
    (h : ∀ q, C.Aligned (edge q) N (cap q) (coeff q)) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ρ, 0 < ρ → ρ ≤ R / 2 →
      MixedDiscs (edge q) N (cap q) (coeff q) V R ρ := by
  cases isEmpty_or_nonempty Q with
  | inl hempty => exact ⟨1, zero_lt_one, fun q => isEmptyElim q⟩
  | inr hne =>
    obtain ⟨q₀⟩ := hne
    obtain ⟨R, hp, hR⟩ := C.radius (h q₀)
    exact ⟨R, hp, fun q _ _ hρ => C.discs hR hρ (h q) (hol q)⟩

end CompactChanges
end Leading

/-- Constructor for the normalized-counterexample argument with no radii
and no `MixedDiscs` hypotheses as input. -/
def LaurentFamily.ofCompactChanges [T2Space Y] [CompactSpace Y] [Finite I]
    (C : Leading.CompactChanges A U V) (full : ∀ p, ∃ j, p ∈ V j)
    (cover : iSup U = ⊤) (N : Edges U Torus) (closedN : Cech.Closed N)
    (edge : Q → Edges U Torus) (closed : ∀ q, Cech.Closed (edge q))
    (nontrivial : ∀ q, Cech.classOf cover (edge q) (closed q) ≠ 0)
    (cap : Q → ℕ) (coeff : Q → ℕ → I → Y → ℂ)
    (hol : ∀ q l, l ≤ cap q → Hol A U (coeff q l))
    (germ : ∀ q j k p, p ∈ U j → p ∈ U k →
      Nonempty (GeometricOverlap (edge q) N (cap q) (coeff q) j k p))
    (aligned : ∀ q, C.Aligned (edge q) N (cap q) (coeff q)) :
    LaurentFamily A U Q :=
  let h := C.uniform edge cap coeff hol aligned
  { cover := cover
    inner := V
    sub := fun k => Set.Subset.trans subset_closure (C.inner k)
    full := full
    R := h.choose
    Rpos := h.choose_spec.1
    ρ₀ := h.choose / 2
    positive := half_pos h.choose_spec.1
    normal := N
    closedN := closedN
    edge := edge
    closed := closed
    nontrivial := nontrivial
    cap := cap
    coeff := coeff
    hol := hol
    germ := germ
    discs := h.choose_spec.2 }

end
end KT3

#print axioms KT3.Leading.BaseAnalyticAt.pull
#print axioms KT3.Leading.compact_tube
#print axioms KT3.Leading.CompactChanges.representative
#print axioms KT3.Leading.CompactChanges.center
#print axioms KT3.Leading.CompactChanges.radius
#print axioms KT3.Leading.CompactChanges.discs
#print axioms KT3.Leading.CompactChanges.uniform
#print axioms KT3.LaurentFamily.ofCompactChanges