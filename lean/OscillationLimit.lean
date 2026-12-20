import GeneralCounter

/-!
# A quantitative substitute for the Montel extraction in (4.11)

Propagate the ANNS oscillation estimate through a connected chart. The
phase is allowed to depend on the sequence index. This controls the entire
sequence of rotated functions without fixing a limiting character first.
-/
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



namespace KT3.LaurentFamily
open Leading Laurent Set
noncomputable section
variable {Y : TopCat.{0}} {I Q : Type} {U : I → Opens Y}
  {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A U Q}
  [CompactSpace Y] [ConnectedSpace Y] (s : ∀ n, F.Example n)

def h (n : ℕ) := (s n).data.f 0

theorem unit_bound (n : ℕ) : Normalized U (h s n) := by
  have hc (x : Y) : ∃ j, x ∈ U j := by
    obtain ⟨j,hj⟩ := F.full x
    exact ⟨j,F.sub _ hj⟩
  have hp := (shrinking_mem (by norm_num : (0:ℝ) < 2) n).1.le
  obtain ⟨hb,hs⟩ := sup_finite hc ((s n).data.hol 0 (Nat.zero_le _))
    (unitary _) hp (s n).defect
  rw [(s n).sharp] at hs
  exact ⟨fun j x hx => (norm_le_sup hb hx).trans_eq (s n).sharp,hs⟩

theorem deficit :
    ∃ D : ℝ, 0 < D ∧ ∀ n i x, x ∈ U i →
      1 - ‖h s n i x‖ ≤ D * shrinking 2 n := by
  obtain ⟨P⟩ := refinement A U (fun x => by
    obtain ⟨j,hj⟩ := F.full x
    exact ⟨j,F.sub _ hj⟩)
  obtain ⟨K,hK,ht⟩ := P.transfer
  refine ⟨2*K+1,by linarith,?_⟩
  intro n i x hx
  obtain ⟨j,hj⟩ := P.covers x
  have hp := (shrinking_mem (by norm_num : (0:ℝ) < 2) n).1.le
  have h1 := P.normalized_deficit hK ht ((s n).data.hol 0 (Nat.zero_le _))
    (unit_bound s n) (unitary _) hp (s n).defect j x hj
  have h2 := norm_compare (unitary _) (s n).defect (P.inside _ hj) hx
  unfold h
  linarith

def unitPhase (z : ℂ) := if z = 0 then 1 else phase z

theorem unitPhase_spec (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖unitPhase z‖ = 1 ∧ ‖z - unitPhase z‖ = 1 - ‖z‖ := by
  unfold unitPhase
  split
  · subst z; simp
  · rename_i h
    rw [norm_sub_rev]
    exact ⟨norm_phase h,norm_phase_sub h hz⟩

private theorem local_constant_prop {Z : Type} [TopologicalSpace Z]
    {U : Set Z} (hc : IsPreconnected U) (P : Z → Prop)
    (step : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ U ∧ (P x ↔ P y))
    {p : Z} (hp : p ∈ U) (start : P p) : ∀ x ∈ U, P x := by
  have op (Q : Z → Prop) (h : ∀ x y, (P x ↔ P y) → Q x → Q y) :
      IsOpen {x | x ∈ U ∧ Q x} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨hz,hQ⟩
    filter_upwards [step z hz] with y hy
    exact ⟨hy.1,h z y hy.2 hQ⟩
  intro x hx
  by_contra hbad
  obtain ⟨z,_,⟨_,hok⟩,_,hnot⟩ := hc _ _
    (op P (fun _ _ e => e.mp)) (op (fun y => ¬P y) (fun _ _ e => mt e.mpr))
    (fun y hy => (em (P y)).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩))
    ⟨p,hp,hp,start⟩ ⟨x,hx,hx,hbad⟩
  exact hnot hok

def LocalRate (i : I) (b : ℕ → ℂ) :=
  (∀ n, ‖b n‖ = 1) ∧ ∀ x ∈ U i, ∃ W : Opens Y, x ∈ W ∧ W ≤ U i ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n y, y ∈ W → ‖h s n i y - b n‖ ≤ K * shrinking 2 n

theorem rotate (i : I) (hi : IsConnected (U i : Set Y)) :
    ∃ b : ℕ → ℂ, LocalRate s i b := by
  obtain ⟨p,hp⟩ := hi.nonempty
  obtain ⟨D,hD,hd⟩ := deficit s
  let b n := unitPhase (h s n i p)
  have spec (n : ℕ) := unitPhase_spec (h s n i p) ((unit_bound s n).1 i p hp)
  refine ⟨b,fun n => (spec n).1,?_⟩
  let ok (x : Y) := ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖h s n i x - b n‖ ≤ K * shrinking 2 n
  have start : ok p := ⟨D,hD.le,fun n => (spec n).2.trans_le (hd n i p hp)⟩
  have move (W : Opens Y) (hw : W ≤ U i) (osc : Oscillation A (U i) W)
      (x : Y) (hx : x ∈ W) (hg : ok x) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n y, y ∈ W → ‖h s n i y - b n‖ ≤ K * shrinking 2 n := by
    obtain ⟨K,hK,hb⟩ := hg
    refine ⟨4*D+K, by positivity,?_⟩
    intro n y hy
    have he := osc _ ((s n).data.hol 0 (Nat.zero_le _) i) ((unit_bound s n).1 i) y x hy hx
    apply (norm_sub_le_norm_sub_add_norm_sub _ (h s n i x) _).trans
    rw [add_mul,mul_assoc]
    exact add_le_add (he.trans (mul_le_mul_of_nonneg_left (hd n i x (hw hx)) (by norm_num))) (hb n)
  have step (z : Y) (hz : z ∈ U i) : ∀ᶠ y in 𝓝 z, y ∈ U i ∧ (ok z ↔ ok y) := by
    obtain ⟨W,hw,hs,_,osc⟩ := small_window A hz
    filter_upwards [W.isOpen.mem_nhds hw] with y hy
    have m (v u : Y) (hv : v ∈ W) (hu : u ∈ W) (h : ok v) : ok u := by
      obtain ⟨K,hK,hb⟩ := move W hs osc v hv h
      exact ⟨K,hK,fun n => hb n u hu⟩
    exact ⟨hs hy,m _ _ hw hy, m _ _ hy hw⟩
  intro x hx
  obtain ⟨W,hw,hs,_,osc⟩ := small_window A hx
  exact ⟨W,hw,hs,move W hs osc x hw (local_constant_prop hi.isPreconnected ok step hp start x hx)⟩

end
end KT3.LaurentFamily

#print axioms KT3.LaurentFamily.unit_bound
#print axioms KT3.LaurentFamily.deficit
#print axioms KT3.LaurentFamily.rotate
