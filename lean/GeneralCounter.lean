import GeometricScale
import DirectLimit
import Countersequence

/-! # A uniform estimate for varying coefficient classes and pole caps -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



namespace KT3
open Leading Laurent
noncomputable section
variable {Y : TopCat.{0}} {I Q : Type} {U : I → Opens Y}

structure LaurentFamily (A : ComplexGeometry.Atlas Y) (U : I → Opens Y) (Q : Type) where
  cover : iSup U = ⊤
  inner : I → Set Y
  sub : ∀ j, inner j ⊆ (U j : Set Y)
  full : ∀ p, ∃ j, p ∈ inner j
  R : ℝ
  Rpos : 0 < R
  ρ₀ : ℝ
  positive : 0 < ρ₀
  normal : Edges U Torus
  closedN : Cech.Closed normal
  edge : Q → Edges U Torus
  closed : ∀ q, Cech.Closed (edge q)
  nontrivial : ∀ q, Cech.classOf cover (edge q) (closed q) ≠ 0
  cap : Q → ℕ
  coeff : Q → ℕ → I → Y → ℂ
  hol : ∀ q l, l ≤ cap q → Hol A U (coeff q l)
  germ : ∀ q j k p, p ∈ U j → p ∈ U k →
    Nonempty (GeometricOverlap (edge q) normal (cap q) (coeff q) j k p)
  discs : ∀ q ρ, 0 < ρ → ρ ≤ ρ₀ → MixedDiscs (edge q) normal (cap q) (coeff q) inner R ρ

namespace LaurentFamily
variable {A : ComplexGeometry.Atlas Y} (F : LaurentFamily A U Q)

def Uniform : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ F.ρ₀ ∧
    ∀ (q : Q) (M : ℝ), 0 ≤ M → CircleBound U (F.cap q) (F.coeff q) ρ M →
      ∀ j x, x ∈ U j → ‖F.coeff q 0 j x‖ ≤ C * M

structure Example (n : ℕ) where
  q : Q
  factor : ℂ
  nz : factor ≠ 0
  data : LaurentData A (F.edge q) F.normal (F.cap q)
  scaled : data.f = fun l j p => factor * F.coeff q l j p
  sharp : supNorm U (data.f 0) = 1
  circles : CircleBound U (F.cap q) data.f (shrinking F.ρ₀ n) (shrinking 1 n)
  defect : Residual U (transition (F.edge q)) (data.f 0) (shrinking 2 n)

variable [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]

/-- Boundedness on the outer open sets follows from the ANNS estimate. -/
theorem bounded (q : Q) {M ρ : ℝ} (hM : 0 ≤ M) (hr : 0 < ρ) (hr' : ρ ≤ F.ρ₀)
    (h : CircleBound U (F.cap q) (F.coeff q) ρ M) :
    BddAbove (sizes U (F.coeff q 0)) := by
  obtain ⟨d,e,D,hD⟩ := distance_data A
  obtain ⟨K,_,est⟩ := euclidean A F.cover hD
  have hres := (F.discs q ρ hr hr').residual (F.closed q) F.Rpos hr F.sub F.full h
  have hb := ((residual_iff (by positivity : 0 ≤ 2 * M)).mp hres).1
  exact (est _ (F.closed q) _ (F.hol q 0 (Nat.zero_le _)) hb).1

theorem witness (h : ¬ F.Uniform) (n : ℕ) :
    ∃ (q : Q) (M : ℝ), 0 ≤ M ∧ CircleBound U (F.cap q) (F.coeff q) (shrinking F.ρ₀ n) M ∧
      HasValue U (F.coeff q 0) ∧ BddAbove (sizes U (F.coeff q 0)) ∧
      ((n:ℝ)+1) * M < supNorm U (F.coeff q 0) := by
  obtain ⟨hr,hr'⟩ := shrinking_mem F.positive n
  have hf : ¬ ∀ (q : Q) (M : ℝ), 0 ≤ M →
      CircleBound U (F.cap q) (F.coeff q) (shrinking F.ρ₀ n) M →
      ∀ j x, x ∈ U j → ‖F.coeff q 0 j x‖ ≤ ((n:ℝ)+1) * M :=
    fun he => h ⟨_,_,by positivity,hr,hr',he⟩
  push Not at hf
  obtain ⟨q,M,hM,hc,j,p,hp,hl⟩ := hf
  have hb := F.bounded q hM hr hr' hc
  have hh : 0 < ‖F.coeff q 0 j p‖ := lt_of_le_of_lt (by positivity) hl
  exact ⟨q,M,hM,hc,⟨j,p,hp,norm_pos_iff.mp hh⟩,hb,hl.trans_le (norm_le_sup hb hp)⟩

/-- Normalize on the outer cover. The loss of the factor two in the
residual estimate is harmless, and no maximum needs to be attained. -/
theorem normalize (h : ¬ F.Uniform) (n : ℕ) : Nonempty (F.Example n) := by
  obtain ⟨q,M,hM,hc,hv,hb,hl⟩ := F.witness h n
  let s := supNorm U (F.coeff q 0)
  have hp : 0 < s := lt_of_le_of_lt (by positivity) hl
  let c := (↑s : ℂ)⁻¹
  have hn : ‖c‖ = s⁻¹ := by unfold c; rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have nz : c ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (inv_ne_zero hp.ne'))
  let L := LaurentData.ofGeometry (F.coeff q) (F.hol q) hv (F.germ q)
  have hs : ‖c‖ * M ≤ shrinking 1 n := by
    rw [hn,shrinking, inv_mul_eq_div]
    apply (div_le_div_iff₀ hp (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact hl.le
  have hc' : CircleBound U (F.cap q) (L.scale c nz).f (shrinking F.ρ₀ n) (shrinking 1 n) :=
    fun j p hp' w hw => (hc.scale c j p hp' w hw).trans hs
  refine ⟨q,c,nz,L.scale c nz,rfl,?_,hc',?_⟩
  · change supNorm U (fun j p => c * F.coeff q 0 j p) = 1
    rw [supNorm_scale _ _ _ hb,hn]
    exact inv_mul_cancel₀ hp.ne'
  · obtain ⟨hr,hr'⟩ := shrinking_mem F.positive n
    have he : shrinking 2 n = 2 * shrinking 1 n := by unfold shrinking; ring
    rw [he]
    exact ((F.discs q _ hr hr').scale c).residual (F.closed q) F.Rpos hr F.sub F.full hc'

end LaurentFamily
end
end KT3
#print axioms KT3.LaurentFamily.bounded
#print axioms KT3.LaurentFamily.witness
#print axioms KT3.LaurentFamily.normalize
