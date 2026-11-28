import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Tauto

namespace MatchingDecomposition

open Finset

variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (p : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  univ.image fun r => (r, p r)

def Perfect (A : Finset (Edge n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), edges p ⊆ A

def Mixed (S : Finset (Edge n)) (p : Equiv.Perm (Fin n)) : Prop :=
  (edges p ∩ S).Nonempty ∧ (edges p \ S).Nonempty

private theorem edge_mem (p : Equiv.Perm (Fin n)) (r : Fin n) : (r, p r) ∈ edges p :=
  mem_image.mpr ⟨r, mem_univ _, rfl⟩

private theorem mem_edge_iff (p : Equiv.Perm (Fin n)) (e : Edge n) :
    e ∈ edges p ↔ e.2 = p e.1 := by
  rcases e with ⟨r, c⟩
  simp [edges, eq_comm]

private theorem card_edges (p : Equiv.Perm (Fin n)) : (edges p).card = n := by
  rw [edges, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact Fintype.card_fin n

private theorem card_ge {A : Finset (Edge n)} (h : Perfect A) : n ≤ A.card := by
  obtain ⟨p, hp⟩ := h
  simpa [card_edges p] using card_mono hp

private theorem matching_of_card {A : Finset (Edge n)} (h : Perfect A) (hc : A.card = n) :
    ∃ p : Equiv.Perm (Fin n), A = edges p := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, (eq_of_subset_of_card_le hp (by rw [hc, card_edges])).symm⟩

private theorem two_edges (a b : Edge n) (hr : a.1 ≠ b.1) (hc : a.2 ≠ b.2) :
    ∃ p : Equiv.Perm (Fin n), a ∈ edges p ∧ b ∈ edges p := by
  let p₁ := Equiv.swap a.1 a.2
  have ha : p₁ a.1 = a.2 := Equiv.swap_apply_left _ _
  have hb : p₁ b.1 ≠ a.2 := by
    rw [← ha]
    exact fun h => hr (p₁.injective h).symm
  let p₂ := Equiv.swap (p₁ b.1) b.2
  refine ⟨p₁.trans p₂, (mem_edge_iff _ _).2 ?_, (mem_edge_iff _ _).2 ?_⟩
  · change a.2 = p₂ (p₁ a.1)
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb.symm hc]
  · exact (Equiv.swap_apply_left (p₁ b.1) b.2).symm

private theorem outside_pair (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hpair : ({a, b} : Finset (Fin n)).card ≤ 2 := card_le_two
  have hlt : ({a,b} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, by simpa using hc⟩

private theorem some_mixed (hn : 3 ≤ n) {S : Finset (Edge n)}
    (a b : Edge n) (ha : a ∈ S) (hb : b ∉ S) : ∃ p, Mixed S p := by
  obtain ⟨r, hra, hrb⟩ := outside_pair hn a.1 b.1
  obtain ⟨c, hca, hcb⟩ := outside_pair hn a.2 b.2
  by_cases hx : (r,c) ∈ S
  · obtain ⟨p, hp, hq⟩ := two_edges (r,c) b hrb hcb
    exact ⟨p, ⟨(r,c), mem_inter.mpr ⟨hp,hx⟩⟩, ⟨b, mem_sdiff.mpr ⟨hq,hb⟩⟩⟩
  · obtain ⟨p, hp, hq⟩ := two_edges a (r,c) hra.symm hca.symm
    exact ⟨p, ⟨a, mem_inter.mpr ⟨hp,ha⟩⟩, ⟨(r,c), mem_sdiff.mpr ⟨hq,hx⟩⟩⟩

private theorem left_right_card (S : Finset (Edge n)) (p : Equiv.Perm (Fin n)) :
    (edges p ∩ S).card + (edges p \ S).card = n := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun e h₁ h₂ =>
    (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2)]
  have h : (edges p ∩ S) ∪ (edges p \ S) = edges p := by ext e; simp
  rw [h, card_edges]

private theorem union_mixed (S : Finset (Edge n)) (p : Equiv.Perm (Fin n)) :
    (edges p ∩ S) ∪ (edges p \ S) = edges p := by ext e; simp

private theorem short_right {S : Finset (Edge n)} {p : Equiv.Perm (Fin n)}
    (hm : Mixed S p) : ¬ Perfect (edges p \ S) := by
  intro hp
  have := card_ge hp
  have := left_right_card S p
  have := card_pos.mpr hm.1
  omega

private theorem short_left {S : Finset (Edge n)} {p : Equiv.Perm (Fin n)}
    (hm : Mixed S p) : ¬ Perfect (edges p ∩ S) := by
  intro hp
  have := card_ge hp
  have := left_right_card S p
  have := card_pos.mpr hm.2
  omega

private theorem one_row {p : Equiv.Perm (Fin n)} {a b : Edge n}
    (ha : a ∈ edges p) (hb : b ∈ edges p) (hr : a.1 = b.1) : a = b := by
  exact Prod.ext hr ((mem_edge_iff _ _).1 ha |>.trans
    ((congrArg p hr).trans ((mem_edge_iff _ _).1 hb).symm))

private theorem one_col {p : Equiv.Perm (Fin n)} {a b : Edge n}
    (ha : a ∈ edges p) (hb : b ∈ edges p) (hc : a.2 = b.2) : a = b := by
  apply one_row ha hb
  apply p.injective
  rw [← (mem_edge_iff _ _).1 ha, ← (mem_edge_iff _ _).1 hb, hc]

private theorem swapped_matching {S : Finset (Edge n)} {p q : Equiv.Perm (Fin n)}
    (hp : Perfect ((edges p ∩ S) ∪ (edges q \ S)))
    (hq : Perfect ((edges q ∩ S) ∪ (edges p \ S))) :
    ∃ t : Equiv.Perm (Fin n), (edges p ∩ S) ∪ (edges q \ S) = edges t := by
  have cardCombine (r s : Equiv.Perm (Fin n)) :
      ((edges r ∩ S) ∪ (edges s \ S)).card = (edges r ∩ S).card + (edges s \ S).card :=
    card_union_of_disjoint (disjoint_left.2 fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2)
  have e1 := cardCombine p q
  have e2 := cardCombine q p
  have h1 := left_right_card S p
  have h2 := left_right_card S q
  have hep := card_ge hp
  have heq := card_ge hq
  exact matching_of_card hp (by omega)

private theorem bool_eq_of_ne_same (a b c : Bool) : a ≠ c → b ≠ c → a = b := by
  cases a <;> cases b <;> cases c <;> simp

/-- Every proper block of at least two edges of `Kₙ,ₙ`, for `n ≥ 3`, needs more than
one bit to summarize its presence/absence pattern for bipartite perfect matching. -/
theorem perfect_matching_not_one_bit (hn : 3 ≤ n) (S : Finset (Edge n))
    (hS : 2 ≤ S.card) (hproper : S ≠ univ) :
    ¬ ∃ (f : Finset (Edge n) → Bool) (g : Bool → Finset (Edge n) → Prop),
      ∀ A ⊆ S, ∀ B : Finset (Edge n), Disjoint B S →
        (Perfect (A ∪ B) ↔ g (f A) B) := by
  rintro ⟨f, g, h⟩
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ : ∃ b : Edge n, b ∉ S := by
    by_contra! hc
    exact hproper (eq_univ_of_forall hc)
  obtain ⟨p, hp⟩ := some_mixed hn a b ha hb
  have disj (q : Equiv.Perm (Fin n)) : Disjoint (edges q \ S) S :=
    disjoint_left.2 fun _ hq hs => (mem_sdiff.mp hq).2 hs
  have accepted (q : Equiv.Perm (Fin n)) : g (f (edges q ∩ S)) (edges q \ S) :=
    (h _ inter_subset_right _ (disj q)).mp (by rw [union_mixed]; exact ⟨q, Subset.rfl⟩)
  have no_signal (q : Equiv.Perm (Fin n)) (hq : Mixed S q) :
      ¬ g (f ∅) (edges q \ S) := by
    intro hg
    have hq' := (h ∅ (empty_subset _) _ (disj q)).mpr hg
    exact short_right hq (by simpa using hq')
  have hi (q : Equiv.Perm (Fin n)) (hq : Mixed S q) : f (edges q ∩ S) ≠ f ∅ := by
    intro he
    apply no_signal q hq
    simpa only [he] using accepted q
  have same (q : Equiv.Perm (Fin n)) (hq : Mixed S q) :
      f (edges q ∩ S) = f (edges p ∩ S) := by
    exact bool_eq_of_ne_same _ _ _ (hi q hq) (hi p hp)
  have no_whole (q : Equiv.Perm (Fin n)) (hq : edges q ⊆ S) : False := by
    have gq : g (f (edges q)) ∅ := (h _ hq ∅ (by simp)).mp (by simpa using
      (show Perfect (edges q) from ⟨q, Subset.rfl⟩))
    have ga : ¬ g (f ∅) ∅ := by
      intro hzero
      have hz : Perfect (∅ : Finset (Edge n)) := by
        simpa using (h ∅ (empty_subset _) ∅ (by simp)).mpr hzero
      have := card_ge hz
      simp at this
      omega
    have neq : f (edges q) ≠ f ∅ := fun he => ga (he ▸ gq)
    have eq : f (edges q) = f (edges p ∩ S) := by
      exact bool_eq_of_ne_same _ _ _ neq (hi p hp)
    have hp0 := (h (edges p ∩ S) inter_subset_right ∅ (by simp)).mpr (eq ▸ gq)
    exact short_left hp (by simpa using hp0)
  have mixes {q : Equiv.Perm (Fin n)} {e : Edge n} (he : e ∈ edges q) (hes : e ∈ S) : Mixed S q := by
    refine ⟨⟨e, mem_inter.mpr ⟨he,hes⟩⟩, ?_⟩
    by_contra hnone
    apply no_whole q
    intro e' hq
    by_contra hnS
    exact hnone ⟨e', mem_sdiff.mpr ⟨hq,hnS⟩⟩
  have combine (r q : Equiv.Perm (Fin n)) (hr : Mixed S r) (hq : Mixed S q) :
      ∃ t : Equiv.Perm (Fin n), (edges r ∩ S) ∪ (edges q \ S) = edges t := by
    have e := (same r hr).trans (same q hq).symm
    apply swapped_matching
    · exact (h _ inter_subset_right _ (disj q)).mpr (e.symm ▸ accepted q)
    · exact (h _ inter_subset_right _ (disj r)).mpr (e ▸ accepted r)
  obtain ⟨u, hu⟩ := hp.1
  obtain ⟨v, hv⟩ := hp.2
  have hvr : v.1 ≠ u.1 := by
    intro he
    have eq := one_row (mem_sdiff.mp hv).1 (mem_inter.mp hu).1 he
    exact (mem_sdiff.mp hv).2 (eq.symm ▸ (mem_inter.mp hu).2)
  have hvc : v.2 ≠ u.2 := by
    intro he
    have eq := one_col (mem_sdiff.mp hv).1 (mem_inter.mp hu).1 he
    exact (mem_sdiff.mp hv).2 (eq.symm ▸ (mem_inter.mp hu).2)
  have together (e : Edge n) (hes : e ∈ S) :
      ∃ t : Equiv.Perm (Fin n), e ∈ edges t ∧ v ∈ edges t := by
    let q := Equiv.swap e.1 e.2
    have he : e ∈ edges q := (mem_edge_iff _ _).2 (Equiv.swap_apply_left _ _).symm
    obtain ⟨t, ht⟩ := combine q p (mixes he hes) hp
    exact ⟨t, ht ▸ mem_union_left _ (mem_inter.mpr ⟨he,hes⟩), ht ▸ mem_union_right _ hv⟩
  have outside_row (e : Edge n) (he : e.1 = v.1) : e ∉ S := by
    intro hes
    obtain ⟨t, het, hvt⟩ := together e hes
    exact (mem_sdiff.mp hv).2 (one_row het hvt he ▸ hes)
  have outside_col (e : Edge n) (he : e.2 = v.2) : e ∉ S := by
    intro hes
    obtain ⟨t, het, hvt⟩ := together e hes
    exact (mem_sdiff.mp hv).2 (one_col het hvt he ▸ hes)
  have block_eq (x : Edge n) (hx : x ∈ S) : x = u := by
    apply Prod.ext
    · by_contra hnRow
      let z : Edge n := (u.1, v.2)
      have hnCol : x.2 ≠ v.2 := fun he => outside_col x he hx
      obtain ⟨q, hxq, hzq⟩ := two_edges x z hnRow hnCol
      obtain ⟨t, ht⟩ := combine p q hp (mixes hxq hx)
      have hu' : u ∈ edges t := ht ▸ mem_union_left _ hu
      have hz' : z ∈ edges t := ht ▸ mem_union_right _ (mem_sdiff.mpr ⟨hzq,outside_col z rfl⟩)
      have he : z = u := one_row hz' hu' rfl
      have hc : z.2 = u.2 := congrArg Prod.snd he
      exact hvc hc
    · by_contra hnCol
      let z : Edge n := (v.1, u.2)
      have hnRow : x.1 ≠ v.1 := fun he => outside_row x he hx
      obtain ⟨q, hxq, hzq⟩ := two_edges x z hnRow hnCol
      obtain ⟨t, ht⟩ := combine p q hp (mixes hxq hx)
      have hu' : u ∈ edges t := ht ▸ mem_union_left _ hu
      have hz' : z ∈ edges t := ht ▸ mem_union_right _ (mem_sdiff.mpr ⟨hzq,outside_row z rfl⟩)
      have he : z = u := one_col hz' hu' rfl
      have hr : z.1 = u.1 := congrArg Prod.fst he
      exact hvr hr
  have hsub : S ⊆ {u} := fun x hx => mem_singleton.mpr (block_eq x hx)
  have hle := card_mono hsub
  simp only [card_singleton] at hle
  omega

end MatchingDecomposition
