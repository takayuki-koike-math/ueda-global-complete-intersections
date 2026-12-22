import DPLowerJacobian

/-! # §2.2. A disk on the preceding intersection, transverse to the next equation -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}

theorem rank_dimension {m n l : ℕ} {x : T.X} {f : T.X → H l}
    (a : T.A.Pure m) (b : T.A.Pure n) (e : m = n)
    (hf : Function.Surjective (fderiv ℂ (f ∘ (a.coord x).symm) (a.coord x x))) :
    Function.Surjective (fderiv ℂ (f ∘ (b.coord x).symm) (b.coord x x)) := by
  subst n
  exact hf

variable {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)}
    (h : FullRank s b) (hc : ∀ j : Fin (r+1), ConnectedSpace (partialZero s j.val))

include h hc in
theorem FullRank.tuple (j : Fin (r+1)) (bd : T.A.Pure ((j.val+1)+(r-j.val+1))) :
    IsTransverse (Y := TopCat.of (partialZero s j.val)) (A := ((h.selected hc).smooth j).atlas)
      ((h.selected hc).smooth j).inclusionMap bd (suffix s j) := by
  intro p
  obtain ⟨W,a,hw,ha⟩ := h j p.val p.property
  exact ⟨W,a,hw,(suffix_zero s j a hw).mp p.property,
    rank_dimension (x := p.val) (f := components (suffix s j) a) b bd (by omega) ha⟩

theorem tail_zero (j : Fin (r+1)) {x : T.X} {W : Opens T.X} (a : Frame T.L.sheaf W)
    (hx : x ∈ W) {t : ℂ}
    (he : components (suffix s j) a x = t • ray 0) :
    x ∈ partialZero s (j.val+1) := by
  intro l hl
  let k : Fin (r-j.val) := ⟨l.val-(j.val+1),by omega⟩
  have hk : suffixIndex j k.succ = l := by
    apply Fin.ext
    change j.val + (l.val-(j.val+1)+1) = l.val
    omega
  apply (Strict.zero_iff s a hx l).mpr
  rw [← hk]
  change components (suffix s j) a x k.succ = 0
  rw [he,Pi.smul_apply,ray_succ]
  exact smul_zero _

include h hc in
theorem FullRank.disk (j : Fin (r+1)) (x : T.X) (hx : x ∈ partialZero s j.val) :
    ∃ (W : Opens T.X) (a : Frame T.L.sheaf W) (f : H 1 → T.X),
      x ∈ W ∧ f 0 = x ∧ (Atlas.plain 1).RegularAt T.A f 0 ∧
      ∀ᶠ t in 𝓝 0, f t ∈ partialZero s (j.val+1) ∧ components s a (f t) j = t 0 := by
  let Y := TopCat.of (partialZero s j.val)
  let := hc j
  let p : Y := ⟨x,hx⟩
  obtain ⟨W,a,hw,_⟩ := h j x hx
  have bd : T.A.Pure ((j.val+1)+(r-j.val+1)) := by
    rw [show j.val+1+(r-j.val+1) = r+2 by omega]
    exact b
  obtain ⟨f,ef,hf,hj⟩ := (h.tuple hc j bd).disk (p := p) 0 a hw
  refine ⟨W,a,f,hw,ef,hf,?_⟩
  filter_upwards [hj] with t ht
  refine ⟨tail_zero j a ht.2.1 ht.2.2,?_⟩
  change components (suffix s j) a (f t) 0 = t 0
  rw [ht.2.2,Pi.smul_apply,smul_eq_mul,ray_zero,mul_one]

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.rank_dimension
#print axioms KT3.CI.DP.Down.FullRank.tuple
#print axioms KT3.CI.DP.Down.tail_zero
#print axioms KT3.CI.DP.Down.FullRank.disk
