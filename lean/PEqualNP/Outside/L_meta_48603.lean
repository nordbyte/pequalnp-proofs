import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48603
def bigNat_0 : Nat := 0x7ff7ffbffbffdfff7ffbffdffefffabffdffebffdaddfff56eeefffbffefffbb7776ffff6bfffdd7fffbfffd7fffbfffdfffe
def bigNat_1 : Nat := 0x110004001000448889000094000228000400028000400020000
def bigNat_2 : Nat := 0x80080040040020008004002001000540020014002522000a91000000000000000000000000000000000000000000000000000
def bigNat_3 : Nat := 0x3ffc0000003ffc000fff88001ffe00000c1fff10ee012a84aa12a99033212ab084a84c095384a9d095204a9c255615b16d96d976c4db26d976c9b65eda94ecb7614ecac4b7b12ee00003ffe0003b0776ffff080001d7fffbfffd00003fffdfffe
def bigNat_4 : Nat := 0x3ff80000007ff8001ffe00023ffc0003ffc201fff460e025589562558230542557609525512a90956d12ab895504aba2cd2a6ae6ab34b4d5e6ab3579aa66aaeb565a2eb424975d462e0fff8000fff837076ffff600001d00003fffd7fff80001fffe
def bigNat_5 : Nat := 0x7ff8000001fff0000001ffefff800000003ffd81c00006e0649912644992855064984212638124cc9264024cc92664932c4b74db89b8cdd3b719b8cdc76e3db80b5c5ae8bdd89c4af56e2e0000000fffb8770600006bfffc17fff800017fffbfffdfffe
def bigNat_6 : Nat := 0x7ff0000000001fff7ffbffc00000003ffdffe800001dfff5000a8e6a39a8e68066708e1a4a39cdc4731239894737239b91cd07267133133099da66d33699a4cc93033999ccb31901dace5440efffbffe00000777000006bfffdc0000000017fffbfffc0000
def bigNat_7 : Nat := 0x7ff7ffbffbffc000000000000000003ffdffebffdac00000000cf073c1cf07330000f01c6bc1f19783e3c1f078383c1c1e0e07b87dc3dc3ee1e3871c38e1c70f1c03be1df0bbe1ad1cf00084efffbffefffbb000000006bfffdd7fffbfffc0000000000000
def bigNat_8 : Nat := 0x7ff7ffbffbffdfff7ffbffdffefffa800000000000000000000eff83fe0ff83b7766ffe003fe0007fc03fe007fc03fe01ff007c07e03e03f01fc07e03f01f80fe02bc01e003c00001f000008efffbffefffbb7776ffff00000000000000000000000000000
def bigNat_9 : Nat := 0x7ff7ffbffbffdfff7ffbffdffefffabffdffebffdaddfff56eeefffbffefffbb7776ffff6bfffdd7fffbfffd7fffbfffdfffe
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 404
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst0 (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  bif Nat.beq (cov d l v) l then tst0 d l e v F else false
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(0, 17), (17, 34), (34, 51), (51, 53), (53, 70), (70, 87), (87, 89), (89, 93), (93, 110), (110, 112), (112, 115), (115, 132), (132, 135), (135, 139), (139, 143), (143, 147), (147, 150), (150, 154), (154, 168), (168, 182), (182, 196), (196, 200)]
def segsY : List (ℕ × ℕ) := [(200, 204), (204, 208), (208, 211), (211, 213), (213, 215), (215, 229), (229, 233), (233, 236), (236, 238), (238, 241), (241, 254), (254, 256), (256, 269), (269, 282), (282, 284), (284, 286), (286, 300), (300, 313), (313, 326), (326, 339), (339, 353), (353, 366), (366, 378), (378, 391), (391, 403)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma state_covers {t k k' z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k z v S) (hl : Live R m T k' t S) :
    Nat.beq (cov (pos' t) l v) l = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
    rw [sp_bit, hli] at hw; simp at hw
  | true =>
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩

lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, state_covers X hs hm.1, Bool.cond_true]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  simp only [cv, bR, state_covers X hs hl, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_48603.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_48603.X → L_meta_48603.X → Bool) → List L_meta_48603.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_48603.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_48603.X → L_meta_48603.X → Bool) → List L_meta_48603.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48603.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : Nat × Nat) : Nat := if e.1 < 6 then rawP.getD e.1 0 ||| rawP.getD e.2 0 else if e.1 < 12 then rawP.getD (e.1-6) 0 &&& rawP.getD e.2 0 else rawP.getD (e.1-12) 0 ^^^ ((AA ||| (2^1 - 1)) ||| (AA <<< NN))
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (7, 2), (7, 3), (7, 4), (7, 5), (8, 3), (8, 4), (8, 5), (9, 4), (9, 5), (10, 5), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0)]
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 1 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_9
def cutMasks : List ℕ := [0x15b16d96dbffc4db26dbffc9b6fffa94edffe14ecac5fff12ee012abffe12abb0776ffff084a85d7fffbfffd09523fffdfffe, 0x2cd2a6bffab34b4d7ffab35ffea66abffd65a3ffc249fff462e0fff8956fff837076ffff609525d12a93fffd7fff89551fffe, 0x4b77ff89b8cddfff19b8cddffefff80b5c5aebffd89c4af56e2e4991264fffb8770649846bfffc17fff926417fffbfffdfffe, 0x7ff7133133099fff7ffbffda4cc9303ffdffeb31901dfff5440efffbffe8e68077708e1a6bfffdc4731239897fffbfffd1cd0, 0x7ff7ffbffbffde3871c38e1c70f1c03ffdffebffdad1cf00084efffbffefffbb0000f01c6bfffdd7fffbfffc78383c1c1e0e0, 0x7ff7ffbffbffdfff7ffbffdffefffabc01e003c00001f000008efffbffefffbb7776ffff03fe0007fc03fe007fc03fe01ff00, 0xfffffffffe893ffffffe893fffa1277fff489fffff3f484ef11fffffb55fffe6fccded54f7ffff3f6ac7b562fffffb563daa9, 0xffffffd197ffffffa197ffe865fffdd14bfffd14bdfe8a2b9f1fdaa7fffdaa7dcfabdaa89ffffeafffff6a92ed547ffffb545, 0xfffb247fffffec48fffffff891c247ffffffff4227e3ffff91f9fffffffb66d7aaf9ffffded9c7edb337ffffdb336d99b6cd3, 0x8d9fffffffffe25992cc967fffffffcc666337ffffe2531afff57195c65fffff998fffffb5c6323ffffffffeb8c8dc647ffff, 0x847823c23c11ffffffffffffffffffc41e20f441e53ffffffff30f8c3e30f8ccffffffff943e0e687c1c3e0ffffffffffffff, 0x83f81fc1fc0fe03f81fc0fe07f01fd7ffffffffffffffffffff1007c01f007c48899001ffffffffffffffffffffffffffffff]
def oldKz (Z : ℕ) : ℕ := (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (cutMasks.getD i 0) else x) 0
def pairDrops : List Nat := [0x4902486483240490648324192064a84a425204a4241fff022e00008002000830076ffff000005d00013fffd000200011fffe, 0x13049809844c093009844c126fff8004c12600cc88402b12e200080020008380706008008020017fff8020100403fffdfffe, 0x10210110110084822413ffc80448101089ffe1008005fff10400022bffe022800770020a080885c01110088901123fffc0450, 0x11814c14c3ffc41820c106083050c010e1ffe10e0ac0870008401023ffe1023b00001008084081d7fffbfffc0810040802040, 0x1401601603ffc4c02603ffc980fffa9400a001400000b00000801283ffe1283b0776ffff004a000094004a00094004a002500, 0x8508288288143051828815ffe24280a1440a3ffc00840d462200110044fff807006010460042010088004417fff80441fffe, 0x20420220220109047ffa21120880203ffd0482210009fff44000fff81120448070700412601105c0221011097fff811100890, 0x2882843ffaa20a085042821410a0403ffd4503ffc24145000040fff8814fff8300002014608121d10283fffc10280814040a0, 0x2c02a03ffab00b407ffab01ffea602ac016002c0000170000080fff8940fff837076ffff00940001280094001280094004a00, 0x4264130130099fff093049824c0930031818c831901c08e5440e080020008000770008006bfffc00400020017fffbfffc1000, 0x4b07ff8980cc123011808c046031800b405a0bffd8904a00080e4011004fffb8000040046bfffc17fff900402008100408020, 0x4807ff8800c01fff1800c01ffefff8080040008000004000000e4981260fffb877064980012600024c01260024c0126009300, 0x7ff7103103081c206103081840c1003ffdffeb3010118c00000efffbffe80600000080186bfffdc40302018040302018100c0, 0x7ff7003003001fff7ffbffda00c80030018003000001a000000efffbffe8e00077708e0002380004700238004700238011c00, 0x7ff7ffbffbffde007003801c00f0003801c003800001c000000efffbffefffbb0000f00003c000078003c00078003c001e000, 0xffffffc104083fff810408204101054102081c103d3e080a911fc807201c8064cc89c80097fffe2e40472002e404720239001, 0xfffa007ffe002800fffe00300180077fff001e002723000e9119fffe911a4446a8c9a450d691432d22069122d221691034881, 0x880ffffffc8022009004803fff200748024017ffff22400af1156115845fffe6988d6144b584323b08c58462b088d8442c229, 0x8048024024013ffffffc013fff00274012009401253e004ef1130d043410d044fccd0d4094340a2868043402ffffc34221a09, 0x8248124124092024812409204901257ffe089fffff3e084ef11100540150054488890014f7ffff3802c40162ffffc016200a9, 0xfff9005007ffe400a007ffe8014005d003fffd0025e2800b91199227fff922558aa992289e48c2ac91264892c9106488b2441, 0x810fffc087ffe0108084042021fffdc0420214043de2020a9f1550854215087d898b50a09542122ffffd4212a84054206a105, 0x802801401400bfff8017ffe005fffdc00a005400a53e002b9f130a842a10a84ccfab0aa0942a0a28540c2a0285447fffe1505, 0x83281941940ca03281940ca0650195414bfffc14bdfe0a2b9f11002400900244888900089ffffeaffffc009280147fffe0045, 0x8488247fffffe04882441220910247c42221144227e2110a91f13004c01300578889ffff94c002298027fffe98004c0026003, 0x8408204204102040ffffffe0810207c4022014402523ffff91f1060c183060c4aaf9ffff941806683014180f83034181a0c13, 0x8088044044022008804402201100457ffffffc0227e3ffff91f1006c01b006c48899001bdc01c7e80337ffff80334019a00d3, 0x841820c20c106041820c107fffffffc4062034406522101afff101840610184c998fffff940602280c0c060680c0c0607ffff, 0x81980cc0cc06601980cc06603300cd40660337ffffe2031afff100140050014488890005b400323ffffffffe8008c0047ffff, 0x807803c03c01e007803c01e00f003d401e00f401e53ffffffff1000c003000c48899000394000e68001c000ffffffffffffff]
def kz (Z : Nat) : Nat := if Z < 4096 then oldKz Z else pairDrops.getD (Z-4096) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 89
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_48603.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48603.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht

def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma imp_ts {E Q : List (ℕ × ℕ)} {L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] 0 L) (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 (L - 1) t p.1 p.2 = false) : Imp E 0 L :=
  imp_of hE hp hL hI (Or.inr h)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z136_check : okE [] [] (136, 6) = true := by decide +kernel
lemma z136_bound : Imp [] 136 6 :=
  imp_okE (Or.inl rfl) z136_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z516_check : okE [] [] (516, 7) = true := by decide +kernel
lemma z516_bound : Imp [] 516 7 :=
  imp_okE (Or.inl rfl) z516_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z544_check : okE [] [] (544, 6) = true := by decide +kernel
lemma z544_bound : Imp [] 544 6 :=
  imp_okE (Or.inl rfl) z544_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2049_check : okE [] [] (2049, 7) = true := by decide +kernel
lemma z2049_bound : Imp [] 2049 7 :=
  imp_okE (Or.inl rfl) z2049_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2050_check : okE [] [] (2050, 7) = true := by decide +kernel
lemma z2050_bound : Imp [] 2050 7 :=
  imp_okE (Or.inl rfl) z2050_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2304_check : okE [] [] (2304, 7) = true := by decide +kernel
lemma z2304_bound : Imp [] 2304 7 :=
  imp_okE (Or.inl rfl) z2304_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2560_check : okE [] [] (2560, 7) = true := by decide +kernel
lemma z2560_bound : Imp [] 2560 7 :=
  imp_okE (Or.inl rfl) z2560_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z3072_check : okE [] [] (3072, 7) = true := by decide +kernel
lemma z3072_bound : Imp [] 3072 7 :=
  imp_okE (Or.inl rfl) z3072_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1_check : okE [] [] (1, 8) = true := by decide +kernel
lemma z1_bound : Imp [] 1 8 :=
  imp_okE (Or.inl rfl) z1_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2_check : okE [] [] (2, 8) = true := by decide +kernel
lemma z2_bound : Imp [] 2 8 :=
  imp_okE (Or.inl rfl) z2_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z4_check : okE [] [] (4, 8) = true := by decide +kernel
lemma z4_bound : Imp [] 4 8 :=
  imp_okE (Or.inl rfl) z4_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z8_check : okE [] [] (8, 8) = true := by decide +kernel
lemma z8_bound : Imp [] 8 8 :=
  imp_okE (Or.inl rfl) z8_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z16_check : okE [] [] (16, 7) = true := by decide +kernel
lemma z16_bound : Imp [] 16 7 :=
  imp_okE (Or.inl rfl) z16_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z32_check : okE [] [] (32, 9) = true := by decide +kernel
lemma z32_bound : Imp [] 32 9 :=
  imp_okE (Or.inl rfl) z32_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z64_check : okE [] [] (64, 8) = true := by decide +kernel
lemma z64_bound : Imp [] 64 8 :=
  imp_okE (Or.inl rfl) z64_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z128_check : okE [] [] (128, 9) = true := by decide +kernel
lemma z128_bound : Imp [] 128 9 :=
  imp_okE (Or.inl rfl) z128_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z256_check : okE [] [] (256, 8) = true := by decide +kernel
lemma z256_bound : Imp [] 256 8 :=
  imp_okE (Or.inl rfl) z256_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z512_check : okE [] [] (512, 9) = true := by decide +kernel
lemma z512_bound : Imp [] 512 9 :=
  imp_okE (Or.inl rfl) z512_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1024_check : okE [] [] (1024, 9) = true := by decide +kernel
lemma z1024_bound : Imp [] 1024 9 :=
  imp_okE (Or.inl rfl) z1024_check (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2048_check : okE [] [] (2048, 10) = true := by decide +kernel
lemma z2048_bound : Imp [] 2048 10 :=
  imp_okE (Or.inl rfl) z2048_check (by simp)

def rt : List (ℕ × ℕ) := [(1, 8), (2, 8), (4, 8), (8, 8), (16, 7), (32, 9), (64, 8), (128, 9), (256, 8), (512, 9), (1024, 9), (2048, 10), (136, 6), (516, 7), (544, 6), (2049, 7), (2050, 7), (2304, 7), (2560, 7), (3072, 7)]
lemma rt_known : ∀ e ∈ rt, Imp [] e.1 e.2 := by
  intro e he
  simp only [rt, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z1_bound
  · exact z2_bound
  · exact z4_bound
  · exact z8_bound
  · exact z16_bound
  · exact z32_bound
  · exact z64_bound
  · exact z128_bound
  · exact z256_bound
  · exact z512_bound
  · exact z1024_bound
  · exact z2048_bound
  · exact z136_bound
  · exact z516_bound
  · exact z544_bound
  · exact z2049_bound
  · exact z2050_bound
  · exact z2304_bound
  · exact z2560_bound
  · exact z3072_bound

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma root_p : pOk 0 rt = true := by decide +kernel
end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma state_covers {t k k' z : ℕ} {v : List W} {S : Finset ℕ}
    (hs : StOk P T l k t z v S) (hl : Live R m T k' t S) :
    Nat.beq (cov (pos' t) l v) l = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro i
  cases hli : l.testBit i with
  | false =>
    by_contra hc
    obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
    rw [sp_bit, hli] at hw; simp at hw
  | true =>
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
    obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩

lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    simp only [tst, state_covers X hs hm.1, Bool.cond_true]
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_48603.X → L_meta_48603.X → Bool) → List L_meta_48603.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_48603.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_48603.X → L_meta_48603.X → Bool) → List L_meta_48603.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48603.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_48603.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48603.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk

lemma addGrades {t : ℕ} {before group : List (ℕ × ℕ)}
    (lower : ∀ e ∈ group, Imp [] e.1 e.2)
    (prior : ∀ e ∈ before, HasGrade t (gradedRow t e))
    (checks : group.all (gradeTest t before) = true) :
    ∀ e ∈ group, HasGrade t (gradedRow t e) :=
  fun e he => checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)

lemma joinGrades {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t (gradedRow t e))
    (h2 : ∀ e ∈ b, HasGrade t (gradedRow t e)) :
    ∀ e ∈ a ++ b, HasGrade t (gradedRow t e) :=
  fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)

lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HasGrade t (z,h-t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  change q < h-t+u at hq
  have huq := st.signCount
  obtain ⟨k,v,S,hk,_,_,hS,hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

namespace GradeSplit

lemma scanOr (f g : X → Bool) (v : List X) :
    scan (fun a => f a || g a) v = (scan f v || scan g v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan (fun a => f a || g a) v) true (f a || g a)) =
      ((Bool.rec (motive := fun _ => Bool) (scan f v) true (f a)) ||
        (Bool.rec (motive := fun _ => Bool) (scan g v) true (g a)))
    rw [ih]
    cases f a <;> cases g a <;> simp

lemma pairsCOr (H : ℕ) (f g : X → X → Bool) (v : List X) :
    pairsC H (fun a b => f a b || g a b) v = (pairsC H f v || pairsC H g v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    let g1 := fun x => Bool.rec (motive := fun _ => Bool) false (f a x)
      (hb H (Nat.add a.s x.s))
    let g2 := fun x => Bool.rec (motive := fun _ => Bool) false (g a x)
      (hb H (Nat.add a.s x.s))
    have branch : (fun x => Bool.rec (motive := fun _ => Bool) false (f a x || g a x)
        (hb H (Nat.add a.s x.s))) = (fun x => g1 x || g2 x) := by
      funext x
      dsimp [g1, g2]
      cases hb H (Nat.add a.s x.s) <;> rfl
    change (Bool.rec (motive := fun _ => Bool) (pairsC H (fun a b => f a b || g a b) v) true
      (scan _ v)) = ((Bool.rec (motive := fun _ => Bool) (pairsC H f v) true (scan g1 v)) ||
        (Bool.rec (motive := fun _ => Bool) (pairsC H g v) true (scan g2 v)))
    rw [branch, scanOr, ih]
    cases scan g1 v <;> cases scan g2 v <;> simp

noncomputable def pairOp (bit : Bool) (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u =>
    X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      bif bit then
        h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)
      else
        h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u')
          (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)) c) a

lemma condTrueOr (a b : Bool) : (bif a then true else b) = (a || b) := by
  cases a <;> rfl

lemma pairOpOr (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) :
    pair h = (fun a c => pairOp false h a c || pairOp true h a c) := by
  funext a c
  cases a
  cases c
  simp only [pair, pairOp, bR, Bool.cond_false, Bool.cond_true, condTrueOr]

noncomputable def nodeOp (bit : Bool) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W)
    (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairOp bit (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairOp bit (f1 h)) xs)
      (go (pairOp bit (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)

lemma nodeOpOr (H : ℕ) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat)
    (v : List W) :
    node f d l m g e n z v (fun h xs => pairsC H h (fs xs)) =
      (nodeOp false f d l m g e n z v (fun h xs => pairsC H h (fs xs)) ||
        nodeOp true f d l m g e n z v (fun h xs => pairsC H h (fs xs))) := by
  simp only [node, nodeOp, bR, pairOpOr, pairsCOr]
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl

lemma condOr (b f g p q : Bool) :
    (bif b then f || g else p || q) = ((bif b then f else p) || (bif b then g else q)) := by
  cases b <;> rfl

lemma boolBranchOr (a b v : Bool) :
    (bif a || b then true else v) = ((bif a then true else v) || (bif b then true else v)) := by
  cases a <;> cases b <;> cases v <;> rfl

lemma tstOr (d : Bool) (l e : Nat) (v : List W) (F G : Nat → Bool) :
    tst d l e v (fun y => F y || G y) = (tst d l e v F || tst d l e v G) := by
  simp only [tst, tst0, bR, ← condOr, Bool.false_or]

lemma anySubOr (d : Bool) (l : ℕ) (v : List W) (c : ℕ) (F G : List W → Bool) :
    anySub d l v c (fun r => F r || G r) = (anySub d l v c F || anySub d l v c G) := by
  induction v generalizing c F G with
  | nil => rfl
  | cons w v ih =>
    have eq (c : ℕ) (J : List W → Bool) : anySub d l (w :: v) c J =
        (bif anySub d l v (Nat.lor c (sp d l w.s)) (fun r => J (w :: r)) then true
          else bif Nat.beq (Nat.lor c (cov d l v)) l then anySub d l v c J else false) := by
      simp only [anySub, bR, st_eq]
    simp only [eq, ih, condTrueOr]
    cases Nat.beq (Nat.lor c (cov d l v)) l <;>
      simp only [Bool.cond_false, Bool.cond_true, Bool.false_or, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

noncomputable def topOp (bit : Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeOp bit (BinarySearch.look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

noncomputable def startOp (bit : Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topOp bit l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

noncomputable def chkOp (bit : Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startOp bit l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

lemma topOpOr (l m g K H ph k t z : ℕ) (v : List W) :
    BinarySearch.topC l m g K H ph k t z v =
      (topOp false l m g K H ph k t z v || topOp true l m g K H ph k t z v) := by
  simp only [BinarySearch.topC, topOp, bR, ← condOr, Bool.or_self, ← tstOr]
  congr 2
  funext y
  rw [nodeOpOr]
  exact boolBranchOr _ _ _

lemma startOpOr (l m g B K t p H ph : ℕ) (v : List W) :
    BinarySearch.startv l m g B K t p H ph v =
      (startOp false l m g B K t p H ph v || startOp true l m g B K t p H ph v) := by
  simp only [BinarySearch.startv, startOp, child, bR, st_eq, ← condOr, Bool.or_self, topOpOr]

lemma chkOpOr (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    BinarySearch.chk E Q Z K t H ph =
      (chkOp false E Q Z K t H ph || chkOp true E Q Z K t H ph) := by
  simp only [BinarySearch.chk, chkOp, frc_eq, st_eq, ← anySubOr, startOpOr]

lemma gateIf (a b : Bool) : (bif a then b else false) = (a && b) := by
  cases a <;> rfl

lemma andOrDist (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by
  cases a <;> rfl

lemma insOr (o : W) (v : List W) (F G : List W → Bool) :
    ins o v (fun r => F r || G r) = (ins o v F || ins o v G) := by
  induction v generalizing F G with
  | nil => rfl
  | cons w v ih =>
    have step (h : List W → Bool) : ins o (w :: v) h =
        Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
          (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s))
          (Nat.ble w.s o.s) := rfl
    simp only [step]
    cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;>
      first | rfl | exact ih (fun r => F (w :: r)) (fun r => G (w :: r))

lemma putOr (m s x y : ℕ) (v : List W) (F G : List W → Bool) :
    put m s x y v (fun r => F r || G r) = (put m s x y v F || put m s x y v G) := by
  simp only [put, st_eq, bR, insOr]
  cases Nat.beq s m <;> cases Nat.beq s 0 <;> rfl

lemma midOrF (F G : ℕ → List W → Bool) (m g e n z : ℕ)
    (v : List W) (a c : W) (da dc s x y : ℕ) :
    mid (fun q r => F q r || G q r) m g e n z v a c da dc s x y =
      (mid F m g e n z v a c da dc s x y || mid G m g e n z v a c da dc s x y) := by
  simp only [mid, kids, child, st_eq, rm_eq, bR, condTrueOr, gateIf,
    putOr, andOrDist]
  ac_rfl

lemma pairOpOrF (bit : Bool)
    (F G : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    pairOp bit (fun a c da dc s x y => F a c da dc s x y || G a c da dc s x y) =
      (fun a c => pairOp bit F a c || pairOp bit G a c) := by
  funext a c
  cases a
  cases c
  cases bit <;> rfl

lemma nodeOpOrF (H : ℕ) (bit : Bool) (F G : ℕ → List W → Bool)
    (d : Bool) (l m g e n z : ℕ) (v : List W) :
    nodeOp bit (fun q r => F q r || G q r) d l m g e n z v (fun h xs => pairsC H h (fs xs)) =
      (nodeOp bit F d l m g e n z v (fun h xs => pairsC H h (fs xs)) ||
        nodeOp bit G d l m g e n z v (fun h xs => pairsC H h (fs xs))) := by
  let P := mid F m g e (Nat.pred n) z v
  let Q := mid G m g e (Nat.pred n) z v
  let R := mid (fun q r => F q r || G q r) m g e (Nat.pred n) z v
  have h0 : f0 R = (fun a c da dc s x y => f0 P a c da dc s x y || f0 Q a c da dc s x y) := by
    funext a c da dc s x y
    simp only [P, Q, R, f0, bR, midOrF, gateIf, andOrDist]
  have h1 : f1 R = (fun a c da dc s x y => f1 P a c da dc s x y || f1 Q a c da dc s x y) := by
    funext a c da dc s x y
    simp only [P, Q, R, f1, bR, midOrF, gateIf, andOrDist]
  have h2 : f2 R = (fun a c da dc s x y => f2 P a c da dc s x y || f2 Q a c da dc s x y) := by
    funext a c da dc s x y
    simp only [P, Q, R, f2, midOrF]
  simp only [nodeOp, bR]
  dsimp only [P, Q, R] at h0 h1 h2
  simp only [h0, h1, h2, pairOpOrF, pairsCOr, condOr]

lemma pairsOrF (F G : X → X → Bool) (xs : List X) :
    pairs (fun a b => F a b || G a b) xs = (pairs F xs || pairs G xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs (fun a b => F a b || G a b) xs) true
      (scan (fun b => F a b || G a b) xs)) =
      ((Bool.rec (motive := fun _ => Bool) (pairs F xs) true (scan (F a) xs)) ||
        (Bool.rec (motive := fun _ => Bool) (pairs G xs) true (scan (G a) xs)))
    simp only [bR, scanOr, ih, condTrueOr, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

def picked (p : X → X → Bool) (h : X → X → Bool) (v : List X) : Bool :=
  pairsS (fun a b => bif p a b then h a b else false) v

lemma pickSplit (p q : X → X → Bool) (h : X → X → Bool) (v : List X) : picked p h v =
    (picked (fun a b => p a b && q a b) h v || picked (fun a b => p a b && !q a b) h v) := by
  simp only [picked, pairsS, ← pairsOrF]
  congr 1
  funext a b
  cases p a b <;> cases q a b <;> simp

lemma nodeOrGo (F : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W)
    (A B : (X → X → Bool) → List X → Bool) :
    node F d l m g e n z v (fun h xs => A h xs || B h xs) =
      (node F d l m g e n z v A || node F d l m g e n z v B) := by
  simp only [node, bR, condOr]

lemma nodePickSplit (F : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W)
    (p q : X → X → Bool) :
    node F d l m g e n z v (picked p) =
      (node F d l m g e n z v (picked (fun a b => p a b && q a b)) ||
        node F d l m g e n z v (picked (fun a b => p a b && !q a b))) := by
  rw [← nodeOrGo]
  congr 1
  funext h xs
  exact pickSplit p q h xs

noncomputable def lookPart (p : X → X → Bool) (finish : Bool) (l m g K fuel : ℕ) :
    ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool) (fun _ _ _ _ => true)
    (fun n _ k t z v =>
      bif Nat.ble v.length 1 then true
      else tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
        (bif finish then BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y else false) ||
          node (BinarySearch.look1 l m g K n (Nat.sub k 1) t) (pos t) l m g
            (Nat.sub (Nat.sub k t) y) v.length z v (picked p))) fuel

lemma lookPartFull (l m g K fuel k t z : ℕ) (v : List W) :
    lookPart (fun _ _ => true) true l m g K fuel k t z v = BinarySearch.look1 l m g K fuel k t z v := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [lookPart, BinarySearch.look1, bR, condTrueOr, Bool.cond_true, Bool.or_comm]
    congr 3

lemma lookPartSplit (p q : X → X → Bool) (finish : Bool) (l m g K fuel k t z : ℕ) (v : List W) :
    lookPart p finish l m g K fuel k t z v =
      (lookPart (fun a b => p a b && q a b) false l m g K fuel k t z v ||
        lookPart (fun a b => p a b && !q a b) finish l m g K fuel k t z v) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [lookPart, ← condOr, Bool.or_self, ← tstOr, Bool.cond_false, Bool.false_or]
    congr 2
    funext y
    rw [nodePickSplit _ _ _ _ _ _ _ _ _ p q]
    simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

noncomputable def topOpLook (F : ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (BinarySearch.mv (BinarySearch.look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (nodeOp bit (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v
        (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

lemma topOpLookOr (F G : ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (l m g K H ph k t z : ℕ) (v : List W) :
    topOpLook (fun a b c u => F a b c u || G a b c u) bit l m g K H ph k t z v =
      (topOpLook F bit l m g K H ph k t z v || topOpLook G bit l m g K H ph k t z v) := by
  simp only [topOpLook, bR, ← condOr, Bool.or_self, ← tstOr, nodeOpOrF]
  congr 2
  funext y
  exact boolBranchOr _ _ _

noncomputable def startOpLook (F : ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topOpLook F bit l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

noncomputable def chkOpLook (slice : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startOpLook (slice l m g K) bit l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

noncomputable def chkOpPart (pick : X → X → Bool) (finish : Bool)
    (bit : Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  chkOpLook (fun l m g K => lookPart pick finish l m g K K) bit E Q Z K t H ph

lemma startOpLookOr (F G : ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (l m g B K t p H ph : ℕ) (v : List W) :
    startOpLook (fun a b c u => F a b c u || G a b c u) bit l m g B K t p H ph v =
      (startOpLook F bit l m g B K t p H ph v || startOpLook G bit l m g B K t p H ph v) := by
  simp only [startOpLook, child, bR, st_eq, ← condOr, Bool.or_self, topOpLookOr]

lemma chkOpLookOr (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool)
    (bit : Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chkOpLook (fun l m g K a b c v => F l m g K a b c v || G l m g K a b c v) bit E Q Z K t H ph =
      (chkOpLook F bit E Q Z K t H ph || chkOpLook G bit E Q Z K t H ph) := by
  simp only [chkOpLook, frc_eq, st_eq, ← anySubOr, startOpLookOr]

lemma chkOpPartFull (bit : Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chkOpPart (fun _ _ => true) true bit E Q Z K t H ph = chkOp bit E Q Z K t H ph := by
  simp only [chkOpPart, chkOpLook, chkOp, startOpLook, startOp, topOpLook, topOp]
  have eq l m g k : lookPart (fun _ _ => true) true l m g k k = BinarySearch.look1 l m g k k := by
    funext a b c v
    exact lookPartFull _ _ _ _ _ _ _ _ _
  simp only [eq]

lemma chkOpPartSplit (p q : X → X → Bool) (finish bit : Bool)
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    chkOpPart p finish bit E Q Z K t H ph =
      (chkOpPart (fun a b => p a b && q a b) false bit E Q Z K t H ph ||
        chkOpPart (fun a b => p a b && !q a b) finish bit E Q Z K t H ph) := by
  simp only [chkOpPart, ← chkOpLookOr]
  congr 1
  funext l m g k a b c v
  exact lookPartSplit p q finish l m g k k a b c v

end GradeSplit

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z104_bound : Imp [] 104 4 :=
  imp_okE (E := []) (Q := []) (e := (104,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z290_bound : Imp [] 290 4 :=
  imp_okE (E := []) (Q := []) (e := (290,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z304_bound : Imp [] 304 4 :=
  imp_okE (E := []) (Q := []) (e := (304,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z580_bound : Imp [] 580 4 :=
  imp_okE (E := []) (Q := []) (e := (580,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z644_bound : Imp [] 644 4 :=
  imp_okE (E := []) (Q := []) (e := (644,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1153_bound : Imp [] 1153 4 :=
  imp_okE (E := []) (Q := []) (e := (1153,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1540_bound : Imp [] 1540 4 :=
  imp_okE (E := []) (Q := []) (e := (1540,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2114_bound : Imp [] 2114 4 :=
  imp_okE (E := []) (Q := []) (e := (2114,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2177_bound : Imp [] 2177 4 :=
  imp_okE (E := []) (Q := []) (e := (2177,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2305_bound : Imp [] 2305 4 :=
  imp_okE (E := []) (Q := []) (e := (2305,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2306_bound : Imp [] 2306 4 :=
  imp_okE (E := []) (Q := []) (e := (2306,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2312_bound : Imp [] 2312 4 :=
  imp_okE (E := []) (Q := []) (e := (2312,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2320_bound : Imp [] 2320 4 :=
  imp_okE (E := []) (Q := []) (e := (2320,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2561_bound : Imp [] 2561 4 :=
  imp_okE (E := []) (Q := []) (e := (2561,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2562_bound : Imp [] 2562 4 :=
  imp_okE (E := []) (Q := []) (e := (2562,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2564_bound : Imp [] 2564 4 :=
  imp_okE (E := []) (Q := []) (e := (2564,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2576_bound : Imp [] 2576 4 :=
  imp_okE (E := []) (Q := []) (e := (2576,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z3073_bound : Imp [] 3073 4 :=
  imp_okE (E := []) (Q := []) (e := (3073,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z3074_bound : Imp [] 3074 4 :=
  imp_okE (E := []) (Q := []) (e := (3074,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z3076_bound : Imp [] 3076 4 :=
  imp_okE (E := []) (Q := []) (e := (3076,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z3080_bound : Imp [] 3080 4 :=
  imp_okE (E := []) (Q := []) (e := (3080,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z5_bound : Imp [] 5 3 :=
  imp_okE (E := []) (Q := []) (e := (5,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z6_bound : Imp [] 6 3 :=
  imp_okE (E := []) (Q := []) (e := (6,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z9_bound : Imp [] 9 3 :=
  imp_okE (E := []) (Q := []) (e := (9,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z12_bound : Imp [] 12 3 :=
  imp_okE (E := []) (Q := []) (e := (12,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z24_bound : Imp [] 24 3 :=
  imp_okE (E := []) (Q := []) (e := (24,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z33_bound : Imp [] 33 3 :=
  imp_okE (E := []) (Q := []) (e := (33,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z34_bound : Imp [] 34 5 :=
  imp_okE (E := []) (Q := []) (e := (34,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z40_bound : Imp [] 40 5 :=
  imp_okE (E := []) (Q := []) (e := (40,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z48_bound : Imp [] 48 5 :=
  imp_okE (E := []) (Q := []) (e := (48,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z66_bound : Imp [] 66 5 :=
  imp_okE (E := []) (Q := []) (e := (66,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z68_bound : Imp [] 68 5 :=
  imp_okE (E := []) (Q := []) (e := (68,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z72_bound : Imp [] 72 5 :=
  imp_okE (E := []) (Q := []) (e := (72,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z80_bound : Imp [] 80 4 :=
  imp_okE (E := []) (Q := []) (e := (80,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z96_bound : Imp [] 96 5 :=
  imp_okE (E := []) (Q := []) (e := (96,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z129_bound : Imp [] 129 5 :=
  imp_okE (E := []) (Q := []) (e := (129,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z132_bound : Imp [] 132 5 :=
  imp_okE (E := []) (Q := []) (e := (132,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z144_bound : Imp [] 144 4 :=
  imp_okE (E := []) (Q := []) (e := (144,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z160_bound : Imp [] 160 4 :=
  imp_okE (E := []) (Q := []) (e := (160,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z257_bound : Imp [] 257 5 :=
  imp_okE (E := []) (Q := []) (e := (257,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z258_bound : Imp [] 258 4 :=
  imp_okE (E := []) (Q := []) (e := (258,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z264_bound : Imp [] 264 5 :=
  imp_okE (E := []) (Q := []) (e := (264,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z272_bound : Imp [] 272 4 :=
  imp_okE (E := []) (Q := []) (e := (272,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z288_bound : Imp [] 288 5 :=
  imp_okE (E := []) (Q := []) (e := (288,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z384_bound : Imp [] 384 3 :=
  imp_okE (E := []) (Q := []) (e := (384,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z513_bound : Imp [] 513 5 :=
  imp_okE (E := []) (Q := []) (e := (513,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z514_bound : Imp [] 514 5 :=
  imp_okE (E := []) (Q := []) (e := (514,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z528_bound : Imp [] 528 5 :=
  imp_okE (E := []) (Q := []) (e := (528,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z576_bound : Imp [] 576 5 :=
  imp_okE (E := []) (Q := []) (e := (576,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z640_bound : Imp [] 640 5 :=
  imp_okE (E := []) (Q := []) (e := (640,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1025_bound : Imp [] 1025 5 :=
  imp_okE (E := []) (Q := []) (e := (1025,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1026_bound : Imp [] 1026 5 :=
  imp_okE (E := []) (Q := []) (e := (1026,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1028_bound : Imp [] 1028 5 :=
  imp_okE (E := []) (Q := []) (e := (1028,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1032_bound : Imp [] 1032 5 :=
  imp_okE (E := []) (Q := []) (e := (1032,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1056_bound : Imp [] 1056 4 :=
  imp_okE (E := []) (Q := []) (e := (1056,4)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1088_bound : Imp [] 1088 3 :=
  imp_okE (E := []) (Q := []) (e := (1088,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1152_bound : Imp [] 1152 5 :=
  imp_okE (E := []) (Q := []) (e := (1152,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1280_bound : Imp [] 1280 3 :=
  imp_okE (E := []) (Q := []) (e := (1280,3)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z1536_bound : Imp [] 1536 5 :=
  imp_okE (E := []) (Q := []) (e := (1536,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2052_bound : Imp [] 2052 5 :=
  imp_okE (E := []) (Q := []) (e := (2052,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2056_bound : Imp [] 2056 5 :=
  imp_okE (E := []) (Q := []) (e := (2056,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2064_bound : Imp [] 2064 5 :=
  imp_okE (E := []) (Q := []) (e := (2064,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2112_bound : Imp [] 2112 5 :=
  imp_okE (E := []) (Q := []) (e := (2112,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma z2176_bound : Imp [] 2176 5 :=
  imp_okE (E := []) (Q := []) (e := (2176,5)) (Or.inl rfl) (by decide +kernel) (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_104 : HasGrade 1 (gradedRow 1 (104, 4)) :=
  checkedGrade (t := 1) (before := []) z104_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_290 : HasGrade 1 (gradedRow 1 (290, 4)) :=
  checkedGrade (t := 1) (before := []) z290_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_304 : HasGrade 1 (gradedRow 1 (304, 4)) :=
  checkedGrade (t := 1) (before := []) z304_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_580 : HasGrade 1 (gradedRow 1 (580, 4)) :=
  checkedGrade (t := 1) (before := []) z580_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_644 : HasGrade 1 (gradedRow 1 (644, 4)) :=
  checkedGrade (t := 1) (before := []) z644_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1153 : HasGrade 1 (gradedRow 1 (1153, 4)) :=
  checkedGrade (t := 1) (before := []) z1153_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1540 : HasGrade 1 (gradedRow 1 (1540, 4)) :=
  checkedGrade (t := 1) (before := []) z1540_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2114 : HasGrade 1 (gradedRow 1 (2114, 4)) :=
  checkedGrade (t := 1) (before := []) z2114_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2177 : HasGrade 1 (gradedRow 1 (2177, 4)) :=
  checkedGrade (t := 1) (before := []) z2177_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2305 : HasGrade 1 (gradedRow 1 (2305, 4)) :=
  checkedGrade (t := 1) (before := []) z2305_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2306 : HasGrade 1 (gradedRow 1 (2306, 4)) :=
  checkedGrade (t := 1) (before := []) z2306_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2312 : HasGrade 1 (gradedRow 1 (2312, 4)) :=
  checkedGrade (t := 1) (before := []) z2312_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2320 : HasGrade 1 (gradedRow 1 (2320, 4)) :=
  checkedGrade (t := 1) (before := []) z2320_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2561 : HasGrade 1 (gradedRow 1 (2561, 4)) :=
  checkedGrade (t := 1) (before := []) z2561_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2562 : HasGrade 1 (gradedRow 1 (2562, 4)) :=
  checkedGrade (t := 1) (before := []) z2562_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2564 : HasGrade 1 (gradedRow 1 (2564, 4)) :=
  checkedGrade (t := 1) (before := []) z2564_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2576 : HasGrade 1 (gradedRow 1 (2576, 4)) :=
  checkedGrade (t := 1) (before := []) z2576_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_3073 : HasGrade 1 (gradedRow 1 (3073, 4)) :=
  checkedGrade (t := 1) (before := []) z3073_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_3074 : HasGrade 1 (gradedRow 1 (3074, 4)) :=
  checkedGrade (t := 1) (before := []) z3074_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_3076 : HasGrade 1 (gradedRow 1 (3076, 4)) :=
  checkedGrade (t := 1) (before := []) z3076_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_3080 : HasGrade 1 (gradedRow 1 (3080, 4)) :=
  checkedGrade (t := 1) (before := []) z3080_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_5 : HasGrade 1 (gradedRow 1 (5, 3)) :=
  checkedGrade (t := 1) (before := []) z5_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_6 : HasGrade 1 (gradedRow 1 (6, 3)) :=
  checkedGrade (t := 1) (before := []) z6_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_9 : HasGrade 1 (gradedRow 1 (9, 3)) :=
  checkedGrade (t := 1) (before := []) z9_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_12 : HasGrade 1 (gradedRow 1 (12, 3)) :=
  checkedGrade (t := 1) (before := []) z12_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_24 : HasGrade 1 (gradedRow 1 (24, 3)) :=
  checkedGrade (t := 1) (before := []) z24_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_33 : HasGrade 1 (gradedRow 1 (33, 3)) :=
  checkedGrade (t := 1) (before := []) z33_bound (by simp) (by decide +kernel)

def gradePrior1_34 : List (ℕ × ℕ) := [(290, 4)]
lemma gradePrior1_34_known : ∀ e ∈ gradePrior1_34, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_34, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_290

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_34 : HasGrade 1 (gradedRow 1 (34, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_34) z34_bound gradePrior1_34_known (by decide +kernel)

def gradePrior1_40 : List (ℕ × ℕ) := [(104, 4)]
lemma gradePrior1_40_known : ∀ e ∈ gradePrior1_40, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_40, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_104

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_40 : HasGrade 1 (gradedRow 1 (40, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_40) z40_bound gradePrior1_40_known (by decide +kernel)

def gradePrior1_48 : List (ℕ × ℕ) := [(304, 4)]
lemma gradePrior1_48_known : ∀ e ∈ gradePrior1_48, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_48, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_48 : HasGrade 1 (gradedRow 1 (48, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_48) z48_bound gradePrior1_48_known (by decide +kernel)

def gradePrior1_66 : List (ℕ × ℕ) := [(2114, 4)]
lemma gradePrior1_66_known : ∀ e ∈ gradePrior1_66, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_66, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2114

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_66 : HasGrade 1 (gradedRow 1 (66, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_66) z66_bound gradePrior1_66_known (by decide +kernel)

def gradePrior1_68 : List (ℕ × ℕ) := [(580, 4)]
lemma gradePrior1_68_known : ∀ e ∈ gradePrior1_68, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_68, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_580

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_68 : HasGrade 1 (gradedRow 1 (68, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_68) z68_bound gradePrior1_68_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_72 : HasGrade 1 (gradedRow 1 (72, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_40) z72_bound gradePrior1_40_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_80 : HasGrade 1 (gradedRow 1 (80, 4)) :=
  checkedGrade (t := 1) (before := []) z80_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_96 : HasGrade 1 (gradedRow 1 (96, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_40) z96_bound gradePrior1_40_known (by decide +kernel)

def gradePrior1_129 : List (ℕ × ℕ) := [(2177, 4), (1153, 4)]
lemma gradePrior1_129_known : ∀ e ∈ gradePrior1_129, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_129, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_2177
  · exact g1_1153

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_129 : HasGrade 1 (gradedRow 1 (129, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_129) z129_bound gradePrior1_129_known (by decide +kernel)

def gradePrior1_132 : List (ℕ × ℕ) := [(644, 4)]
lemma gradePrior1_132_known : ∀ e ∈ gradePrior1_132, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_132, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_644

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_132 : HasGrade 1 (gradedRow 1 (132, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_132) z132_bound gradePrior1_132_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_136 : HasGrade 1 (gradedRow 1 (136, 6)) :=
  checkedGrade (t := 1) (before := []) z136_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_144 : HasGrade 1 (gradedRow 1 (144, 4)) :=
  checkedGrade (t := 1) (before := []) z144_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_160 : HasGrade 1 (gradedRow 1 (160, 4)) :=
  checkedGrade (t := 1) (before := []) z160_bound (by simp) (by decide +kernel)

def gradePrior1_257 : List (ℕ × ℕ) := [(2305, 4)]
lemma gradePrior1_257_known : ∀ e ∈ gradePrior1_257, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_257, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2305

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_257 : HasGrade 1 (gradedRow 1 (257, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_257) z257_bound gradePrior1_257_known (by decide +kernel)

def gradePrior1_258 : List (ℕ × ℕ) := [(290, 4), (2306, 4)]
lemma gradePrior1_258_known : ∀ e ∈ gradePrior1_258, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_258, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_290
  · exact g1_2306

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_258 : HasGrade 1 (gradedRow 1 (258, 4)) :=
  checkedGrade (t := 1) (before := gradePrior1_258) z258_bound gradePrior1_258_known (by decide +kernel)

def gradePrior1_264 : List (ℕ × ℕ) := [(2312, 4)]
lemma gradePrior1_264_known : ∀ e ∈ gradePrior1_264, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_264, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2312

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_264 : HasGrade 1 (gradedRow 1 (264, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_264) z264_bound gradePrior1_264_known (by decide +kernel)

def gradePrior1_272 : List (ℕ × ℕ) := [(304, 4), (2320, 4)]
lemma gradePrior1_272_known : ∀ e ∈ gradePrior1_272, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_272, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_304
  · exact g1_2320

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_272 : HasGrade 1 (gradedRow 1 (272, 4)) :=
  checkedGrade (t := 1) (before := gradePrior1_272) z272_bound gradePrior1_272_known (by decide +kernel)

def gradePrior1_288 : List (ℕ × ℕ) := [(290, 4), (304, 4)]
lemma gradePrior1_288_known : ∀ e ∈ gradePrior1_288, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_288, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_290
  · exact g1_304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_288 : HasGrade 1 (gradedRow 1 (288, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_288) z288_bound gradePrior1_288_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_384 : HasGrade 1 (gradedRow 1 (384, 3)) :=
  checkedGrade (t := 1) (before := []) z384_bound (by simp) (by decide +kernel)

def gradePrior1_513 : List (ℕ × ℕ) := [(2561, 4)]
lemma gradePrior1_513_known : ∀ e ∈ gradePrior1_513, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_513, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2561

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_513 : HasGrade 1 (gradedRow 1 (513, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_513) z513_bound gradePrior1_513_known (by decide +kernel)

def gradePrior1_514 : List (ℕ × ℕ) := [(2562, 4)]
lemma gradePrior1_514_known : ∀ e ∈ gradePrior1_514, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_514, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2562

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_514 : HasGrade 1 (gradedRow 1 (514, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_514) z514_bound gradePrior1_514_known (by decide +kernel)

def gradePrior1_516 : List (ℕ × ℕ) := [(580, 4), (644, 4), (1540, 4), (2564, 4)]
lemma gradePrior1_516_known : ∀ e ∈ gradePrior1_516, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_516, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_580
  · exact g1_644
  · exact g1_1540
  · exact g1_2564

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_516 : HasGrade 1 (gradedRow 1 (516, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_516) z516_bound gradePrior1_516_known (by decide +kernel)

def gradePrior1_528 : List (ℕ × ℕ) := [(2576, 4)]
lemma gradePrior1_528_known : ∀ e ∈ gradePrior1_528, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_528, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_528 : HasGrade 1 (gradedRow 1 (528, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_528) z528_bound gradePrior1_528_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_544 : HasGrade 1 (gradedRow 1 (544, 6)) :=
  checkedGrade (t := 1) (before := []) z544_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_576 : HasGrade 1 (gradedRow 1 (576, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_68) z576_bound gradePrior1_68_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_640 : HasGrade 1 (gradedRow 1 (640, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_132) z640_bound gradePrior1_132_known (by decide +kernel)

def gradePrior1_1025 : List (ℕ × ℕ) := [(1153, 4), (3073, 4)]
lemma gradePrior1_1025_known : ∀ e ∈ gradePrior1_1025, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1025, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_1153
  · exact g1_3073

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1025 : HasGrade 1 (gradedRow 1 (1025, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1025) z1025_bound gradePrior1_1025_known (by decide +kernel)

def gradePrior1_1026 : List (ℕ × ℕ) := [(3074, 4)]
lemma gradePrior1_1026_known : ∀ e ∈ gradePrior1_1026, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1026, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_3074

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1026 : HasGrade 1 (gradedRow 1 (1026, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1026) z1026_bound gradePrior1_1026_known (by decide +kernel)

def gradePrior1_1028 : List (ℕ × ℕ) := [(1540, 4), (3076, 4)]
lemma gradePrior1_1028_known : ∀ e ∈ gradePrior1_1028, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1028, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_1540
  · exact g1_3076

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1028 : HasGrade 1 (gradedRow 1 (1028, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1028) z1028_bound gradePrior1_1028_known (by decide +kernel)

def gradePrior1_1032 : List (ℕ × ℕ) := [(3080, 4)]
lemma gradePrior1_1032_known : ∀ e ∈ gradePrior1_1032, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1032, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1032 : HasGrade 1 (gradedRow 1 (1032, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1032) z1032_bound gradePrior1_1032_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1056 : HasGrade 1 (gradedRow 1 (1056, 4)) :=
  checkedGrade (t := 1) (before := []) z1056_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1088 : HasGrade 1 (gradedRow 1 (1088, 3)) :=
  checkedGrade (t := 1) (before := []) z1088_bound (by simp) (by decide +kernel)

def gradePrior1_1152 : List (ℕ × ℕ) := [(1153, 4)]
lemma gradePrior1_1152_known : ∀ e ∈ gradePrior1_1152, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1152, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_1153

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1152 : HasGrade 1 (gradedRow 1 (1152, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1152) z1152_bound gradePrior1_1152_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1280 : HasGrade 1 (gradedRow 1 (1280, 3)) :=
  checkedGrade (t := 1) (before := []) z1280_bound (by simp) (by decide +kernel)

def gradePrior1_1536 : List (ℕ × ℕ) := [(1540, 4)]
lemma gradePrior1_1536_known : ∀ e ∈ gradePrior1_1536, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1536, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_1540

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1536 : HasGrade 1 (gradedRow 1 (1536, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_1536) z1536_bound gradePrior1_1536_known (by decide +kernel)

def gradePrior1_2049 : List (ℕ × ℕ) := [(2177, 4), (2305, 4), (2561, 4), (3073, 4)]
lemma gradePrior1_2049_known : ∀ e ∈ gradePrior1_2049, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2049, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_2177
  · exact g1_2305
  · exact g1_2561
  · exact g1_3073

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2049 : HasGrade 1 (gradedRow 1 (2049, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_2049) z2049_bound gradePrior1_2049_known (by decide +kernel)

def gradePrior1_2050 : List (ℕ × ℕ) := [(2114, 4), (2306, 4), (2562, 4), (3074, 4)]
lemma gradePrior1_2050_known : ∀ e ∈ gradePrior1_2050, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2050, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_2114
  · exact g1_2306
  · exact g1_2562
  · exact g1_3074

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2050 : HasGrade 1 (gradedRow 1 (2050, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_2050) z2050_bound gradePrior1_2050_known (by decide +kernel)

def gradePrior1_2052 : List (ℕ × ℕ) := [(2564, 4), (3076, 4)]
lemma gradePrior1_2052_known : ∀ e ∈ gradePrior1_2052, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2052, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_2564
  · exact g1_3076

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2052 : HasGrade 1 (gradedRow 1 (2052, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_2052) z2052_bound gradePrior1_2052_known (by decide +kernel)

def gradePrior1_2056 : List (ℕ × ℕ) := [(2312, 4), (3080, 4)]
lemma gradePrior1_2056_known : ∀ e ∈ gradePrior1_2056, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2056, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_2312
  · exact g1_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2056 : HasGrade 1 (gradedRow 1 (2056, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_2056) z2056_bound gradePrior1_2056_known (by decide +kernel)

def gradePrior1_2064 : List (ℕ × ℕ) := [(2320, 4), (2576, 4)]
lemma gradePrior1_2064_known : ∀ e ∈ gradePrior1_2064, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2064, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g1_2320
  · exact g1_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2064 : HasGrade 1 (gradedRow 1 (2064, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_2064) z2064_bound gradePrior1_2064_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2112 : HasGrade 1 (gradedRow 1 (2112, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_66) z2112_bound gradePrior1_66_known (by decide +kernel)

def gradePrior1_2176 : List (ℕ × ℕ) := [(2177, 4)]
lemma gradePrior1_2176_known : ∀ e ∈ gradePrior1_2176, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2176, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g1_2177

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2176 : HasGrade 1 (gradedRow 1 (2176, 5)) :=
  checkedGrade (t := 1) (before := gradePrior1_2176) z2176_bound gradePrior1_2176_known (by decide +kernel)

def gradePrior1_2304 : List (ℕ × ℕ) := [(2305, 4), (2306, 4), (2312, 4), (2320, 4)]
lemma gradePrior1_2304_known : ∀ e ∈ gradePrior1_2304, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2304, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_2305
  · exact g1_2306
  · exact g1_2312
  · exact g1_2320

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2304 : HasGrade 1 (gradedRow 1 (2304, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_2304) z2304_bound gradePrior1_2304_known (by decide +kernel)

def gradePrior1_2560 : List (ℕ × ℕ) := [(2561, 4), (2562, 4), (2564, 4), (2576, 4)]
lemma gradePrior1_2560_known : ∀ e ∈ gradePrior1_2560, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2560, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_2561
  · exact g1_2562
  · exact g1_2564
  · exact g1_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2560 : HasGrade 1 (gradedRow 1 (2560, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_2560) z2560_bound gradePrior1_2560_known (by decide +kernel)

def gradePrior1_3072 : List (ℕ × ℕ) := [(3074, 4), (3076, 4), (3073, 4), (3080, 4)]
lemma gradePrior1_3072_known : ∀ e ∈ gradePrior1_3072, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_3072, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g1_3074
  · exact g1_3076
  · exact g1_3073
  · exact g1_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_3072 : HasGrade 1 (gradedRow 1 (3072, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_3072) z3072_bound gradePrior1_3072_known (by decide +kernel)

def gradePrior1_1 : List (ℕ × ℕ) := [(2177, 4), (2305, 4), (1153, 4), (2561, 4), (3073, 4), (9, 3), (33, 3), (5, 3), (129, 5), (257, 5), (513, 5), (1025, 5), (2049, 7)]
lemma gradePrior1_1_known : ∀ e ∈ gradePrior1_1, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_2177
  · exact g1_2305
  · exact g1_1153
  · exact g1_2561
  · exact g1_3073
  · exact g1_9
  · exact g1_33
  · exact g1_5
  · exact g1_129
  · exact g1_257
  · exact g1_513
  · exact g1_1025
  · exact g1_2049

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1 : HasGrade 1 (gradedRow 1 (1, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_1) z1_bound gradePrior1_1_known (by decide +kernel)

def gradePrior1_2 : List (ℕ × ℕ) := [(290, 4), (2114, 4), (2306, 4), (2562, 4), (3074, 4), (6, 3), (34, 5), (66, 5), (258, 4), (514, 5), (1026, 5), (2050, 7)]
lemma gradePrior1_2_known : ∀ e ∈ gradePrior1_2, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_290
  · exact g1_2114
  · exact g1_2306
  · exact g1_2562
  · exact g1_3074
  · exact g1_6
  · exact g1_34
  · exact g1_66
  · exact g1_258
  · exact g1_514
  · exact g1_1026
  · exact g1_2050

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2 : HasGrade 1 (gradedRow 1 (2, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_2) z2_bound gradePrior1_2_known (by decide +kernel)

def gradePrior1_4 : List (ℕ × ℕ) := [(580, 4), (644, 4), (1540, 4), (2564, 4), (3076, 4), (6, 3), (12, 3), (5, 3), (68, 5), (132, 5), (516, 7), (1028, 5), (2052, 5)]
lemma gradePrior1_4_known : ∀ e ∈ gradePrior1_4, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_580
  · exact g1_644
  · exact g1_1540
  · exact g1_2564
  · exact g1_3076
  · exact g1_6
  · exact g1_12
  · exact g1_5
  · exact g1_68
  · exact g1_132
  · exact g1_516
  · exact g1_1028
  · exact g1_2052

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_4 : HasGrade 1 (gradedRow 1 (4, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_4) z4_bound gradePrior1_4_known (by decide +kernel)

def gradePrior1_8 : List (ℕ × ℕ) := [(104, 4), (2312, 4), (3080, 4), (9, 3), (12, 3), (40, 5), (24, 3), (72, 5), (136, 6), (264, 5), (1032, 5), (2056, 5)]
lemma gradePrior1_8_known : ∀ e ∈ gradePrior1_8, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_8, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_104
  · exact g1_2312
  · exact g1_3080
  · exact g1_9
  · exact g1_12
  · exact g1_40
  · exact g1_24
  · exact g1_72
  · exact g1_136
  · exact g1_264
  · exact g1_1032
  · exact g1_2056

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_8 : HasGrade 1 (gradedRow 1 (8, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_8) z8_bound gradePrior1_8_known (by decide +kernel)

def gradePrior1_16 : List (ℕ × ℕ) := [(304, 4), (2320, 4), (2576, 4), (24, 3), (48, 5), (80, 4), (144, 4), (272, 4), (528, 5), (2064, 5)]
lemma gradePrior1_16_known : ∀ e ∈ gradePrior1_16, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_16, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_304
  · exact g1_2320
  · exact g1_2576
  · exact g1_24
  · exact g1_48
  · exact g1_80
  · exact g1_144
  · exact g1_272
  · exact g1_528
  · exact g1_2064

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_16 : HasGrade 1 (gradedRow 1 (16, 7)) :=
  checkedGrade (t := 1) (before := gradePrior1_16) z16_bound gradePrior1_16_known (by decide +kernel)

def gradePrior1_32 : List (ℕ × ℕ) := [(290, 4), (304, 4), (104, 4), (34, 5), (33, 3), (40, 5), (48, 5), (160, 4), (96, 5), (288, 5), (544, 6), (1056, 4)]
lemma gradePrior1_32_known : ∀ e ∈ gradePrior1_32, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_32, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_290
  · exact g1_304
  · exact g1_104
  · exact g1_34
  · exact g1_33
  · exact g1_40
  · exact g1_48
  · exact g1_160
  · exact g1_96
  · exact g1_288
  · exact g1_544
  · exact g1_1056

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_32 : HasGrade 1 (gradedRow 1 (32, 9)) :=
  checkedGrade (t := 1) (before := gradePrior1_32) z32_bound gradePrior1_32_known (by decide +kernel)

def gradePrior1_64 : List (ℕ × ℕ) := [(580, 4), (104, 4), (2114, 4), (66, 5), (68, 5), (72, 5), (80, 4), (96, 5), (576, 5), (1088, 3), (2112, 5)]
lemma gradePrior1_64_known : ∀ e ∈ gradePrior1_64, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_64, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_580
  · exact g1_104
  · exact g1_2114
  · exact g1_66
  · exact g1_68
  · exact g1_72
  · exact g1_80
  · exact g1_96
  · exact g1_576
  · exact g1_1088
  · exact g1_2112

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_64 : HasGrade 1 (gradedRow 1 (64, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_64) z64_bound gradePrior1_64_known (by decide +kernel)

def gradePrior1_128 : List (ℕ × ℕ) := [(2177, 4), (644, 4), (1153, 4), (129, 5), (132, 5), (136, 6), (160, 4), (144, 4), (384, 3), (640, 5), (1152, 5), (2176, 5)]
lemma gradePrior1_128_known : ∀ e ∈ gradePrior1_128, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_128, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_2177
  · exact g1_644
  · exact g1_1153
  · exact g1_129
  · exact g1_132
  · exact g1_136
  · exact g1_160
  · exact g1_144
  · exact g1_384
  · exact g1_640
  · exact g1_1152
  · exact g1_2176

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_128 : HasGrade 1 (gradedRow 1 (128, 9)) :=
  checkedGrade (t := 1) (before := gradePrior1_128) z128_bound gradePrior1_128_known (by decide +kernel)

def gradePrior1_256 : List (ℕ × ℕ) := [(290, 4), (304, 4), (2305, 4), (2306, 4), (2312, 4), (2320, 4), (257, 5), (258, 4), (272, 4), (264, 5), (288, 5), (384, 3), (1280, 3), (2304, 7)]
lemma gradePrior1_256_known : ∀ e ∈ gradePrior1_256, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_256, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_290
  · exact g1_304
  · exact g1_2305
  · exact g1_2306
  · exact g1_2312
  · exact g1_2320
  · exact g1_257
  · exact g1_258
  · exact g1_272
  · exact g1_264
  · exact g1_288
  · exact g1_384
  · exact g1_1280
  · exact g1_2304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_256 : HasGrade 1 (gradedRow 1 (256, 8)) :=
  checkedGrade (t := 1) (before := gradePrior1_256) z256_bound gradePrior1_256_known (by decide +kernel)

def gradePrior1_512 : List (ℕ × ℕ) := [(580, 4), (644, 4), (1540, 4), (2561, 4), (2562, 4), (2564, 4), (2576, 4), (513, 5), (514, 5), (528, 5), (516, 7), (544, 6), (640, 5), (576, 5), (1536, 5), (2560, 7)]
lemma gradePrior1_512_known : ∀ e ∈ gradePrior1_512, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_512, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_580
  · exact g1_644
  · exact g1_1540
  · exact g1_2561
  · exact g1_2562
  · exact g1_2564
  · exact g1_2576
  · exact g1_513
  · exact g1_514
  · exact g1_528
  · exact g1_516
  · exact g1_544
  · exact g1_640
  · exact g1_576
  · exact g1_1536
  · exact g1_2560

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_512 : HasGrade 1 (gradedRow 1 (512, 9)) :=
  checkedGrade (t := 1) (before := gradePrior1_512) z512_bound gradePrior1_512_known (by decide +kernel)

def gradePrior1_1024 : List (ℕ × ℕ) := [(1153, 4), (1540, 4), (3074, 4), (3076, 4), (3073, 4), (3080, 4), (1032, 5), (1056, 4), (1025, 5), (1088, 3), (1026, 5), (1028, 5), (1152, 5), (1280, 3), (1536, 5), (3072, 7)]
lemma gradePrior1_1024_known : ∀ e ∈ gradePrior1_1024, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_1024, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_1153
  · exact g1_1540
  · exact g1_3074
  · exact g1_3076
  · exact g1_3073
  · exact g1_3080
  · exact g1_1032
  · exact g1_1056
  · exact g1_1025
  · exact g1_1088
  · exact g1_1026
  · exact g1_1028
  · exact g1_1152
  · exact g1_1280
  · exact g1_1536
  · exact g1_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_1024 : HasGrade 1 (gradedRow 1 (1024, 9)) :=
  checkedGrade (t := 1) (before := gradePrior1_1024) z1024_bound gradePrior1_1024_known (by decide +kernel)

def gradePrior1_2048 : List (ℕ × ℕ) := [(2177, 4), (2305, 4), (2114, 4), (2306, 4), (2312, 4), (2320, 4), (2561, 4), (2562, 4), (2564, 4), (2576, 4), (3074, 4), (3076, 4), (3073, 4), (3080, 4), (2052, 5), (2056, 5), (2176, 5), (2049, 7), (2050, 7), (2064, 5), (2112, 5), (2304, 7), (2560, 7), (3072, 7)]
lemma gradePrior1_2048_known : ∀ e ∈ gradePrior1_2048, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [gradePrior1_2048, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_2177
  · exact g1_2305
  · exact g1_2114
  · exact g1_2306
  · exact g1_2312
  · exact g1_2320
  · exact g1_2561
  · exact g1_2562
  · exact g1_2564
  · exact g1_2576
  · exact g1_3074
  · exact g1_3076
  · exact g1_3073
  · exact g1_3080
  · exact g1_2052
  · exact g1_2056
  · exact g1_2176
  · exact g1_2049
  · exact g1_2050
  · exact g1_2064
  · exact g1_2112
  · exact g1_2304
  · exact g1_2560
  · exact g1_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g1_2048 : HasGrade 1 (gradedRow 1 (2048, 10)) :=
  checkedGrade (t := 1) (before := gradePrior1_2048) z2048_bound gradePrior1_2048_known (by decide +kernel)

def chosen1 : List (ℕ × ℕ) := [(290, 4), (304, 4), (580, 4), (2177, 4), (104, 4), (2305, 4), (2114, 4), (644, 4), (1153, 4), (1540, 4), (2306, 4), (2312, 4), (2320, 4), (2561, 4), (2562, 4), (2564, 4), (2576, 4), (3074, 4), (3076, 4), (3073, 4), (3080, 4), (34, 5), (40, 5), (66, 5), (48, 5), (68, 5), (72, 5), (80, 4), (129, 5), (132, 5), (136, 6), (160, 4), (144, 4), (257, 5), (96, 5), (258, 4), (272, 4), (264, 5), (513, 5), (288, 5), (514, 5), (528, 5), (516, 7), (544, 6), (640, 5), (576, 5), (1032, 5), (1056, 4), (1025, 5), (1026, 5), (1028, 5), (1152, 5), (1536, 5), (2052, 5), (2056, 5), (2176, 5), (2049, 7), (2050, 7), (2064, 5), (2112, 5), (2304, 7), (2560, 7), (3072, 7), (1, 8), (256, 8), (4, 8), (2, 8), (8, 8), (64, 8), (16, 7), (512, 9), (128, 9), (32, 9), (1024, 9), (2048, 10)]
lemma chosen1_known : ∀ e ∈ chosen1, HasGrade 1 (gradedRow 1 e) := by
  intro e he
  simp only [chosen1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_290
  · exact g1_304
  · exact g1_580
  · exact g1_2177
  · exact g1_104
  · exact g1_2305
  · exact g1_2114
  · exact g1_644
  · exact g1_1153
  · exact g1_1540
  · exact g1_2306
  · exact g1_2312
  · exact g1_2320
  · exact g1_2561
  · exact g1_2562
  · exact g1_2564
  · exact g1_2576
  · exact g1_3074
  · exact g1_3076
  · exact g1_3073
  · exact g1_3080
  · exact g1_34
  · exact g1_40
  · exact g1_66
  · exact g1_48
  · exact g1_68
  · exact g1_72
  · exact g1_80
  · exact g1_129
  · exact g1_132
  · exact g1_136
  · exact g1_160
  · exact g1_144
  · exact g1_257
  · exact g1_96
  · exact g1_258
  · exact g1_272
  · exact g1_264
  · exact g1_513
  · exact g1_288
  · exact g1_514
  · exact g1_528
  · exact g1_516
  · exact g1_544
  · exact g1_640
  · exact g1_576
  · exact g1_1032
  · exact g1_1056
  · exact g1_1025
  · exact g1_1026
  · exact g1_1028
  · exact g1_1152
  · exact g1_1536
  · exact g1_2052
  · exact g1_2056
  · exact g1_2176
  · exact g1_2049
  · exact g1_2050
  · exact g1_2064
  · exact g1_2112
  · exact g1_2304
  · exact g1_2560
  · exact g1_3072
  · exact g1_1
  · exact g1_256
  · exact g1_4
  · exact g1_2
  · exact g1_8
  · exact g1_64
  · exact g1_16
  · exact g1_512
  · exact g1_128
  · exact g1_32
  · exact g1_1024
  · exact g1_2048

def gradeRoot1 : List (ℕ × ℕ) := chosen1.map (gradedRow 1)

lemma gradeRoot1Known : ∀ e ∈ gradeRoot1, HasGrade 1 e := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact chosen1_known r hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma gradeRoot1OK : pOk 0 gradeRoot1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_104 : HasGrade 2 (gradedRow 2 (104, 4)) :=
  checkedGrade (t := 2) (before := []) z104_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_290 : HasGrade 2 (gradedRow 2 (290, 4)) :=
  checkedGrade (t := 2) (before := []) z290_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_304 : HasGrade 2 (gradedRow 2 (304, 4)) :=
  checkedGrade (t := 2) (before := []) z304_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_580 : HasGrade 2 (gradedRow 2 (580, 4)) :=
  checkedGrade (t := 2) (before := []) z580_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_644 : HasGrade 2 (gradedRow 2 (644, 4)) :=
  checkedGrade (t := 2) (before := []) z644_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1153 : HasGrade 2 (gradedRow 2 (1153, 4)) :=
  checkedGrade (t := 2) (before := []) z1153_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1540 : HasGrade 2 (gradedRow 2 (1540, 4)) :=
  checkedGrade (t := 2) (before := []) z1540_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2114 : HasGrade 2 (gradedRow 2 (2114, 4)) :=
  checkedGrade (t := 2) (before := []) z2114_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2177 : HasGrade 2 (gradedRow 2 (2177, 4)) :=
  checkedGrade (t := 2) (before := []) z2177_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2305 : HasGrade 2 (gradedRow 2 (2305, 4)) :=
  checkedGrade (t := 2) (before := []) z2305_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2306 : HasGrade 2 (gradedRow 2 (2306, 4)) :=
  checkedGrade (t := 2) (before := []) z2306_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2312 : HasGrade 2 (gradedRow 2 (2312, 4)) :=
  checkedGrade (t := 2) (before := []) z2312_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2320 : HasGrade 2 (gradedRow 2 (2320, 4)) :=
  checkedGrade (t := 2) (before := []) z2320_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2561 : HasGrade 2 (gradedRow 2 (2561, 4)) :=
  checkedGrade (t := 2) (before := []) z2561_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2562 : HasGrade 2 (gradedRow 2 (2562, 4)) :=
  checkedGrade (t := 2) (before := []) z2562_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2564 : HasGrade 2 (gradedRow 2 (2564, 4)) :=
  checkedGrade (t := 2) (before := []) z2564_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2576 : HasGrade 2 (gradedRow 2 (2576, 4)) :=
  checkedGrade (t := 2) (before := []) z2576_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_3073 : HasGrade 2 (gradedRow 2 (3073, 4)) :=
  checkedGrade (t := 2) (before := []) z3073_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_3074 : HasGrade 2 (gradedRow 2 (3074, 4)) :=
  checkedGrade (t := 2) (before := []) z3074_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_3076 : HasGrade 2 (gradedRow 2 (3076, 4)) :=
  checkedGrade (t := 2) (before := []) z3076_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_3080 : HasGrade 2 (gradedRow 2 (3080, 4)) :=
  checkedGrade (t := 2) (before := []) z3080_bound (by simp) (by decide +kernel)

def gradePrior2_34 : List (ℕ × ℕ) := [(290, 4)]
lemma gradePrior2_34_known : ∀ e ∈ gradePrior2_34, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_34, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_290

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_34 : HasGrade 2 (gradedRow 2 (34, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_34) z34_bound gradePrior2_34_known (by decide +kernel)

def gradePrior2_40 : List (ℕ × ℕ) := [(104, 4)]
lemma gradePrior2_40_known : ∀ e ∈ gradePrior2_40, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_40, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_104

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_40 : HasGrade 2 (gradedRow 2 (40, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_40) z40_bound gradePrior2_40_known (by decide +kernel)

def gradePrior2_48 : List (ℕ × ℕ) := [(304, 4)]
lemma gradePrior2_48_known : ∀ e ∈ gradePrior2_48, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_48, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_48 : HasGrade 2 (gradedRow 2 (48, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_48) z48_bound gradePrior2_48_known (by decide +kernel)

def gradePrior2_66 : List (ℕ × ℕ) := [(2114, 4)]
lemma gradePrior2_66_known : ∀ e ∈ gradePrior2_66, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_66, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2114

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_66 : HasGrade 2 (gradedRow 2 (66, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_66) z66_bound gradePrior2_66_known (by decide +kernel)

def gradePrior2_68 : List (ℕ × ℕ) := [(580, 4)]
lemma gradePrior2_68_known : ∀ e ∈ gradePrior2_68, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_68, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_580

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_68 : HasGrade 2 (gradedRow 2 (68, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_68) z68_bound gradePrior2_68_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_72 : HasGrade 2 (gradedRow 2 (72, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_40) z72_bound gradePrior2_40_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_80 : HasGrade 2 (gradedRow 2 (80, 4)) :=
  checkedGrade (t := 2) (before := []) z80_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_96 : HasGrade 2 (gradedRow 2 (96, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_40) z96_bound gradePrior2_40_known (by decide +kernel)

def gradePrior2_129 : List (ℕ × ℕ) := [(1153, 4), (2177, 4)]
lemma gradePrior2_129_known : ∀ e ∈ gradePrior2_129, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_129, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_1153
  · exact g2_2177

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_129 : HasGrade 2 (gradedRow 2 (129, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_129) z129_bound gradePrior2_129_known (by decide +kernel)

def gradePrior2_132 : List (ℕ × ℕ) := [(644, 4)]
lemma gradePrior2_132_known : ∀ e ∈ gradePrior2_132, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_132, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_644

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_132 : HasGrade 2 (gradedRow 2 (132, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_132) z132_bound gradePrior2_132_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_136 : HasGrade 2 (gradedRow 2 (136, 6)) :=
  checkedGrade (t := 2) (before := []) z136_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_144 : HasGrade 2 (gradedRow 2 (144, 4)) :=
  checkedGrade (t := 2) (before := []) z144_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_160 : HasGrade 2 (gradedRow 2 (160, 4)) :=
  checkedGrade (t := 2) (before := []) z160_bound (by simp) (by decide +kernel)

def gradePrior2_257 : List (ℕ × ℕ) := [(2305, 4)]
lemma gradePrior2_257_known : ∀ e ∈ gradePrior2_257, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_257, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2305

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_257 : HasGrade 2 (gradedRow 2 (257, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_257) z257_bound gradePrior2_257_known (by decide +kernel)

def gradePrior2_258 : List (ℕ × ℕ) := [(290, 4), (2306, 4)]
lemma gradePrior2_258_known : ∀ e ∈ gradePrior2_258, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_258, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_290
  · exact g2_2306

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_258 : HasGrade 2 (gradedRow 2 (258, 4)) :=
  checkedGrade (t := 2) (before := gradePrior2_258) z258_bound gradePrior2_258_known (by decide +kernel)

def gradePrior2_264 : List (ℕ × ℕ) := [(2312, 4)]
lemma gradePrior2_264_known : ∀ e ∈ gradePrior2_264, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_264, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2312

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_264 : HasGrade 2 (gradedRow 2 (264, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_264) z264_bound gradePrior2_264_known (by decide +kernel)

def gradePrior2_272 : List (ℕ × ℕ) := [(304, 4), (2320, 4)]
lemma gradePrior2_272_known : ∀ e ∈ gradePrior2_272, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_272, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_304
  · exact g2_2320

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_272 : HasGrade 2 (gradedRow 2 (272, 4)) :=
  checkedGrade (t := 2) (before := gradePrior2_272) z272_bound gradePrior2_272_known (by decide +kernel)

def gradePrior2_288 : List (ℕ × ℕ) := [(290, 4), (304, 4)]
lemma gradePrior2_288_known : ∀ e ∈ gradePrior2_288, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_288, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_290
  · exact g2_304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_288 : HasGrade 2 (gradedRow 2 (288, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_288) z288_bound gradePrior2_288_known (by decide +kernel)

def gradePrior2_513 : List (ℕ × ℕ) := [(2561, 4)]
lemma gradePrior2_513_known : ∀ e ∈ gradePrior2_513, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_513, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2561

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_513 : HasGrade 2 (gradedRow 2 (513, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_513) z513_bound gradePrior2_513_known (by decide +kernel)

def gradePrior2_514 : List (ℕ × ℕ) := [(2562, 4)]
lemma gradePrior2_514_known : ∀ e ∈ gradePrior2_514, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_514, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2562

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_514 : HasGrade 2 (gradedRow 2 (514, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_514) z514_bound gradePrior2_514_known (by decide +kernel)

def gradePrior2_516 : List (ℕ × ℕ) := [(644, 4), (1540, 4), (580, 4), (2564, 4)]
lemma gradePrior2_516_known : ∀ e ∈ gradePrior2_516, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_516, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_644
  · exact g2_1540
  · exact g2_580
  · exact g2_2564

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_516 : HasGrade 2 (gradedRow 2 (516, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_516) z516_bound gradePrior2_516_known (by decide +kernel)

def gradePrior2_528 : List (ℕ × ℕ) := [(2576, 4)]
lemma gradePrior2_528_known : ∀ e ∈ gradePrior2_528, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_528, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_528 : HasGrade 2 (gradedRow 2 (528, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_528) z528_bound gradePrior2_528_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_544 : HasGrade 2 (gradedRow 2 (544, 6)) :=
  checkedGrade (t := 2) (before := []) z544_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_576 : HasGrade 2 (gradedRow 2 (576, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_68) z576_bound gradePrior2_68_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_640 : HasGrade 2 (gradedRow 2 (640, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_132) z640_bound gradePrior2_132_known (by decide +kernel)

def gradePrior2_1025 : List (ℕ × ℕ) := [(1153, 4), (3073, 4)]
lemma gradePrior2_1025_known : ∀ e ∈ gradePrior2_1025, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1025, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_1153
  · exact g2_3073

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1025 : HasGrade 2 (gradedRow 2 (1025, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1025) z1025_bound gradePrior2_1025_known (by decide +kernel)

def gradePrior2_1026 : List (ℕ × ℕ) := [(3074, 4)]
lemma gradePrior2_1026_known : ∀ e ∈ gradePrior2_1026, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1026, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_3074

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1026 : HasGrade 2 (gradedRow 2 (1026, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1026) z1026_bound gradePrior2_1026_known (by decide +kernel)

def gradePrior2_1028 : List (ℕ × ℕ) := [(1540, 4), (3076, 4)]
lemma gradePrior2_1028_known : ∀ e ∈ gradePrior2_1028, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1028, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_1540
  · exact g2_3076

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1028 : HasGrade 2 (gradedRow 2 (1028, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1028) z1028_bound gradePrior2_1028_known (by decide +kernel)

def gradePrior2_1032 : List (ℕ × ℕ) := [(3080, 4)]
lemma gradePrior2_1032_known : ∀ e ∈ gradePrior2_1032, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1032, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1032 : HasGrade 2 (gradedRow 2 (1032, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1032) z1032_bound gradePrior2_1032_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1056 : HasGrade 2 (gradedRow 2 (1056, 4)) :=
  checkedGrade (t := 2) (before := []) z1056_bound (by simp) (by decide +kernel)

def gradePrior2_1152 : List (ℕ × ℕ) := [(1153, 4)]
lemma gradePrior2_1152_known : ∀ e ∈ gradePrior2_1152, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1152, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_1153

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1152 : HasGrade 2 (gradedRow 2 (1152, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1152) z1152_bound gradePrior2_1152_known (by decide +kernel)

def gradePrior2_1536 : List (ℕ × ℕ) := [(1540, 4)]
lemma gradePrior2_1536_known : ∀ e ∈ gradePrior2_1536, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1536, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_1540

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1536 : HasGrade 2 (gradedRow 2 (1536, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_1536) z1536_bound gradePrior2_1536_known (by decide +kernel)

def gradePrior2_2049 : List (ℕ × ℕ) := [(2177, 4), (2305, 4), (2561, 4), (3073, 4)]
lemma gradePrior2_2049_known : ∀ e ∈ gradePrior2_2049, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2049, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_2177
  · exact g2_2305
  · exact g2_2561
  · exact g2_3073

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2049 : HasGrade 2 (gradedRow 2 (2049, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_2049) z2049_bound gradePrior2_2049_known (by decide +kernel)

def gradePrior2_2050 : List (ℕ × ℕ) := [(2114, 4), (2306, 4), (2562, 4), (3074, 4)]
lemma gradePrior2_2050_known : ∀ e ∈ gradePrior2_2050, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2050, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_2114
  · exact g2_2306
  · exact g2_2562
  · exact g2_3074

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2050 : HasGrade 2 (gradedRow 2 (2050, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_2050) z2050_bound gradePrior2_2050_known (by decide +kernel)

def gradePrior2_2052 : List (ℕ × ℕ) := [(2564, 4), (3076, 4)]
lemma gradePrior2_2052_known : ∀ e ∈ gradePrior2_2052, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2052, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_2564
  · exact g2_3076

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2052 : HasGrade 2 (gradedRow 2 (2052, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_2052) z2052_bound gradePrior2_2052_known (by decide +kernel)

def gradePrior2_2056 : List (ℕ × ℕ) := [(2312, 4), (3080, 4)]
lemma gradePrior2_2056_known : ∀ e ∈ gradePrior2_2056, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2056, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_2312
  · exact g2_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2056 : HasGrade 2 (gradedRow 2 (2056, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_2056) z2056_bound gradePrior2_2056_known (by decide +kernel)

def gradePrior2_2064 : List (ℕ × ℕ) := [(2320, 4), (2576, 4)]
lemma gradePrior2_2064_known : ∀ e ∈ gradePrior2_2064, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2064, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact g2_2320
  · exact g2_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2064 : HasGrade 2 (gradedRow 2 (2064, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_2064) z2064_bound gradePrior2_2064_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2112 : HasGrade 2 (gradedRow 2 (2112, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_66) z2112_bound gradePrior2_66_known (by decide +kernel)

def gradePrior2_2176 : List (ℕ × ℕ) := [(2177, 4)]
lemma gradePrior2_2176_known : ∀ e ∈ gradePrior2_2176, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2176, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g2_2177

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2176 : HasGrade 2 (gradedRow 2 (2176, 5)) :=
  checkedGrade (t := 2) (before := gradePrior2_2176) z2176_bound gradePrior2_2176_known (by decide +kernel)

def gradePrior2_2304 : List (ℕ × ℕ) := [(2306, 4), (2305, 4), (2320, 4), (2312, 4)]
lemma gradePrior2_2304_known : ∀ e ∈ gradePrior2_2304, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2304, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_2306
  · exact g2_2305
  · exact g2_2320
  · exact g2_2312

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2304 : HasGrade 2 (gradedRow 2 (2304, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_2304) z2304_bound gradePrior2_2304_known (by decide +kernel)

def gradePrior2_2560 : List (ℕ × ℕ) := [(2561, 4), (2562, 4), (2564, 4), (2576, 4)]
lemma gradePrior2_2560_known : ∀ e ∈ gradePrior2_2560, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2560, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_2561
  · exact g2_2562
  · exact g2_2564
  · exact g2_2576

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2560 : HasGrade 2 (gradedRow 2 (2560, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_2560) z2560_bound gradePrior2_2560_known (by decide +kernel)

def gradePrior2_3072 : List (ℕ × ℕ) := [(3074, 4), (3073, 4), (3076, 4), (3080, 4)]
lemma gradePrior2_3072_known : ∀ e ∈ gradePrior2_3072, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_3072, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g2_3074
  · exact g2_3073
  · exact g2_3076
  · exact g2_3080

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_3072 : HasGrade 2 (gradedRow 2 (3072, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_3072) z3072_bound gradePrior2_3072_known (by decide +kernel)

def gradePrior2_1 : List (ℕ × ℕ) := [(1153, 4), (2177, 4), (2305, 4), (2561, 4), (3073, 4), (129, 5), (257, 5), (513, 5), (1025, 5), (2049, 7)]
lemma gradePrior2_1_known : ∀ e ∈ gradePrior2_1, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_1153
  · exact g2_2177
  · exact g2_2305
  · exact g2_2561
  · exact g2_3073
  · exact g2_129
  · exact g2_257
  · exact g2_513
  · exact g2_1025
  · exact g2_2049

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1 : HasGrade 2 (gradedRow 2 (1, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_1) z1_bound gradePrior2_1_known (by decide +kernel)

def gradePrior2_2 : List (ℕ × ℕ) := [(290, 4), (2114, 4), (2306, 4), (2562, 4), (3074, 4), (34, 5), (66, 5), (258, 4), (514, 5), (1026, 5), (2050, 7)]
lemma gradePrior2_2_known : ∀ e ∈ gradePrior2_2, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_290
  · exact g2_2114
  · exact g2_2306
  · exact g2_2562
  · exact g2_3074
  · exact g2_34
  · exact g2_66
  · exact g2_258
  · exact g2_514
  · exact g2_1026
  · exact g2_2050

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2 : HasGrade 2 (gradedRow 2 (2, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_2) z2_bound gradePrior2_2_known (by decide +kernel)

def gradePrior2_4 : List (ℕ × ℕ) := [(644, 4), (1540, 4), (580, 4), (2564, 4), (3076, 4), (68, 5), (132, 5), (516, 7), (1028, 5), (2052, 5)]
lemma gradePrior2_4_known : ∀ e ∈ gradePrior2_4, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_644
  · exact g2_1540
  · exact g2_580
  · exact g2_2564
  · exact g2_3076
  · exact g2_68
  · exact g2_132
  · exact g2_516
  · exact g2_1028
  · exact g2_2052

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_4 : HasGrade 2 (gradedRow 2 (4, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_4) z4_bound gradePrior2_4_known (by decide +kernel)

def gradePrior2_8 : List (ℕ × ℕ) := [(104, 4), (2312, 4), (3080, 4), (40, 5), (72, 5), (136, 6), (264, 5), (1032, 5), (2056, 5)]
lemma gradePrior2_8_known : ∀ e ∈ gradePrior2_8, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_8, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_104
  · exact g2_2312
  · exact g2_3080
  · exact g2_40
  · exact g2_72
  · exact g2_136
  · exact g2_264
  · exact g2_1032
  · exact g2_2056

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_8 : HasGrade 2 (gradedRow 2 (8, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_8) z8_bound gradePrior2_8_known (by decide +kernel)

def gradePrior2_16 : List (ℕ × ℕ) := [(304, 4), (2320, 4), (2576, 4), (48, 5), (80, 4), (144, 4), (272, 4), (528, 5), (2064, 5)]
lemma gradePrior2_16_known : ∀ e ∈ gradePrior2_16, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_16, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_304
  · exact g2_2320
  · exact g2_2576
  · exact g2_48
  · exact g2_80
  · exact g2_144
  · exact g2_272
  · exact g2_528
  · exact g2_2064

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_16 : HasGrade 2 (gradedRow 2 (16, 7)) :=
  checkedGrade (t := 2) (before := gradePrior2_16) z16_bound gradePrior2_16_known (by decide +kernel)

def gradePrior2_32 : List (ℕ × ℕ) := [(104, 4), (290, 4), (304, 4), (40, 5), (34, 5), (48, 5), (96, 5), (160, 4), (288, 5), (544, 6), (1056, 4)]
lemma gradePrior2_32_known : ∀ e ∈ gradePrior2_32, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_32, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_104
  · exact g2_290
  · exact g2_304
  · exact g2_40
  · exact g2_34
  · exact g2_48
  · exact g2_96
  · exact g2_160
  · exact g2_288
  · exact g2_544
  · exact g2_1056

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_32 : HasGrade 2 (gradedRow 2 (32, 9)) :=
  checkedGrade (t := 2) (before := gradePrior2_32) z32_bound gradePrior2_32_known (by decide +kernel)

def gradePrior2_64 : List (ℕ × ℕ) := [(104, 4), (2114, 4), (580, 4), (66, 5), (68, 5), (72, 5), (80, 4), (96, 5), (576, 5), (2112, 5)]
lemma gradePrior2_64_known : ∀ e ∈ gradePrior2_64, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_64, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_104
  · exact g2_2114
  · exact g2_580
  · exact g2_66
  · exact g2_68
  · exact g2_72
  · exact g2_80
  · exact g2_96
  · exact g2_576
  · exact g2_2112

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_64 : HasGrade 2 (gradedRow 2 (64, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_64) z64_bound gradePrior2_64_known (by decide +kernel)

def gradePrior2_128 : List (ℕ × ℕ) := [(1153, 4), (644, 4), (2177, 4), (129, 5), (132, 5), (136, 6), (144, 4), (160, 4), (640, 5), (1152, 5), (2176, 5)]
lemma gradePrior2_128_known : ∀ e ∈ gradePrior2_128, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_128, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_1153
  · exact g2_644
  · exact g2_2177
  · exact g2_129
  · exact g2_132
  · exact g2_136
  · exact g2_144
  · exact g2_160
  · exact g2_640
  · exact g2_1152
  · exact g2_2176

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_128 : HasGrade 2 (gradedRow 2 (128, 9)) :=
  checkedGrade (t := 2) (before := gradePrior2_128) z128_bound gradePrior2_128_known (by decide +kernel)

def gradePrior2_256 : List (ℕ × ℕ) := [(290, 4), (304, 4), (2306, 4), (2305, 4), (2320, 4), (2312, 4), (257, 5), (258, 4), (264, 5), (288, 5), (272, 4), (2304, 7)]
lemma gradePrior2_256_known : ∀ e ∈ gradePrior2_256, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_256, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_290
  · exact g2_304
  · exact g2_2306
  · exact g2_2305
  · exact g2_2320
  · exact g2_2312
  · exact g2_257
  · exact g2_258
  · exact g2_264
  · exact g2_288
  · exact g2_272
  · exact g2_2304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_256 : HasGrade 2 (gradedRow 2 (256, 8)) :=
  checkedGrade (t := 2) (before := gradePrior2_256) z256_bound gradePrior2_256_known (by decide +kernel)

def gradePrior2_512 : List (ℕ × ℕ) := [(644, 4), (1540, 4), (580, 4), (2561, 4), (2562, 4), (2564, 4), (2576, 4), (513, 5), (514, 5), (640, 5), (544, 6), (528, 5), (516, 7), (576, 5), (1536, 5), (2560, 7)]
lemma gradePrior2_512_known : ∀ e ∈ gradePrior2_512, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_512, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_644
  · exact g2_1540
  · exact g2_580
  · exact g2_2561
  · exact g2_2562
  · exact g2_2564
  · exact g2_2576
  · exact g2_513
  · exact g2_514
  · exact g2_640
  · exact g2_544
  · exact g2_528
  · exact g2_516
  · exact g2_576
  · exact g2_1536
  · exact g2_2560

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_512 : HasGrade 2 (gradedRow 2 (512, 9)) :=
  checkedGrade (t := 2) (before := gradePrior2_512) z512_bound gradePrior2_512_known (by decide +kernel)

def gradePrior2_1024 : List (ℕ × ℕ) := [(1153, 4), (1540, 4), (3074, 4), (3073, 4), (3076, 4), (3080, 4), (1025, 5), (1026, 5), (1028, 5), (1032, 5), (1152, 5), (1056, 4), (1536, 5), (3072, 7)]
lemma gradePrior2_1024_known : ∀ e ∈ gradePrior2_1024, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_1024, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_1153
  · exact g2_1540
  · exact g2_3074
  · exact g2_3073
  · exact g2_3076
  · exact g2_3080
  · exact g2_1025
  · exact g2_1026
  · exact g2_1028
  · exact g2_1032
  · exact g2_1152
  · exact g2_1056
  · exact g2_1536
  · exact g2_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_1024 : HasGrade 2 (gradedRow 2 (1024, 9)) :=
  checkedGrade (t := 2) (before := gradePrior2_1024) z1024_bound gradePrior2_1024_known (by decide +kernel)

def gradePrior2_2048 : List (ℕ × ℕ) := [(2177, 4), (2114, 4), (2306, 4), (2305, 4), (2320, 4), (2312, 4), (2561, 4), (2562, 4), (3074, 4), (2564, 4), (3073, 4), (2576, 4), (3076, 4), (3080, 4), (2052, 5), (2049, 7), (2056, 5), (2050, 7), (2064, 5), (2112, 5), (2176, 5), (2304, 7), (2560, 7), (3072, 7)]
lemma gradePrior2_2048_known : ∀ e ∈ gradePrior2_2048, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [gradePrior2_2048, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_2177
  · exact g2_2114
  · exact g2_2306
  · exact g2_2305
  · exact g2_2320
  · exact g2_2312
  · exact g2_2561
  · exact g2_2562
  · exact g2_3074
  · exact g2_2564
  · exact g2_3073
  · exact g2_2576
  · exact g2_3076
  · exact g2_3080
  · exact g2_2052
  · exact g2_2049
  · exact g2_2056
  · exact g2_2050
  · exact g2_2064
  · exact g2_2112
  · exact g2_2176
  · exact g2_2304
  · exact g2_2560
  · exact g2_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g2_2048 : HasGrade 2 (gradedRow 2 (2048, 10)) :=
  checkedGrade (t := 2) (before := gradePrior2_2048) z2048_bound gradePrior2_2048_known (by decide +kernel)

def chosen2 : List (ℕ × ℕ) := [(40, 5), (34, 5), (48, 5), (66, 5), (68, 5), (72, 5), (96, 5), (129, 5), (257, 5), (132, 5), (136, 6), (264, 5), (288, 5), (513, 5), (514, 5), (640, 5), (544, 6), (528, 5), (516, 7), (576, 5), (1025, 5), (1026, 5), (1028, 5), (1032, 5), (1152, 5), (2052, 5), (2049, 7), (2056, 5), (2050, 7), (2064, 5), (2112, 5), (1536, 5), (2176, 5), (2304, 7), (2560, 7), (3072, 7), (1, 8), (2, 8), (8, 8), (16, 7), (4, 8), (32, 9), (64, 8), (256, 8), (128, 9), (512, 9), (1024, 9), (2048, 10)]
lemma chosen2_known : ∀ e ∈ chosen2, HasGrade 2 (gradedRow 2 e) := by
  intro e he
  simp only [chosen2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g2_40
  · exact g2_34
  · exact g2_48
  · exact g2_66
  · exact g2_68
  · exact g2_72
  · exact g2_96
  · exact g2_129
  · exact g2_257
  · exact g2_132
  · exact g2_136
  · exact g2_264
  · exact g2_288
  · exact g2_513
  · exact g2_514
  · exact g2_640
  · exact g2_544
  · exact g2_528
  · exact g2_516
  · exact g2_576
  · exact g2_1025
  · exact g2_1026
  · exact g2_1028
  · exact g2_1032
  · exact g2_1152
  · exact g2_2052
  · exact g2_2049
  · exact g2_2056
  · exact g2_2050
  · exact g2_2064
  · exact g2_2112
  · exact g2_1536
  · exact g2_2176
  · exact g2_2304
  · exact g2_2560
  · exact g2_3072
  · exact g2_1
  · exact g2_2
  · exact g2_8
  · exact g2_16
  · exact g2_4
  · exact g2_32
  · exact g2_64
  · exact g2_256
  · exact g2_128
  · exact g2_512
  · exact g2_1024
  · exact g2_2048

def gradeRoot2 : List (ℕ × ℕ) := chosen2.map (gradedRow 2)

lemma gradeRoot2Known : ∀ e ∈ gradeRoot2, HasGrade 2 e := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact chosen2_known r hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma gradeRoot2OK : pOk 0 gradeRoot2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_34 : HasGrade 3 (gradedRow 3 (34, 5)) :=
  checkedGrade (t := 3) (before := []) z34_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_40 : HasGrade 3 (gradedRow 3 (40, 5)) :=
  checkedGrade (t := 3) (before := []) z40_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_48 : HasGrade 3 (gradedRow 3 (48, 5)) :=
  checkedGrade (t := 3) (before := []) z48_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_66 : HasGrade 3 (gradedRow 3 (66, 5)) :=
  checkedGrade (t := 3) (before := []) z66_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_68 : HasGrade 3 (gradedRow 3 (68, 5)) :=
  checkedGrade (t := 3) (before := []) z68_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_72 : HasGrade 3 (gradedRow 3 (72, 5)) :=
  checkedGrade (t := 3) (before := []) z72_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_96 : HasGrade 3 (gradedRow 3 (96, 5)) :=
  checkedGrade (t := 3) (before := []) z96_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_129 : HasGrade 3 (gradedRow 3 (129, 5)) :=
  checkedGrade (t := 3) (before := []) z129_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_132 : HasGrade 3 (gradedRow 3 (132, 5)) :=
  checkedGrade (t := 3) (before := []) z132_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_136 : HasGrade 3 (gradedRow 3 (136, 6)) :=
  checkedGrade (t := 3) (before := []) z136_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_257 : HasGrade 3 (gradedRow 3 (257, 5)) :=
  checkedGrade (t := 3) (before := []) z257_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_264 : HasGrade 3 (gradedRow 3 (264, 5)) :=
  checkedGrade (t := 3) (before := []) z264_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_288 : HasGrade 3 (gradedRow 3 (288, 5)) :=
  checkedGrade (t := 3) (before := []) z288_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_513 : HasGrade 3 (gradedRow 3 (513, 5)) :=
  checkedGrade (t := 3) (before := []) z513_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_514 : HasGrade 3 (gradedRow 3 (514, 5)) :=
  checkedGrade (t := 3) (before := []) z514_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_516 : HasGrade 3 (gradedRow 3 (516, 7)) :=
  checkedGrade (t := 3) (before := []) z516_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_528 : HasGrade 3 (gradedRow 3 (528, 5)) :=
  checkedGrade (t := 3) (before := []) z528_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_544 : HasGrade 3 (gradedRow 3 (544, 6)) :=
  checkedGrade (t := 3) (before := []) z544_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_576 : HasGrade 3 (gradedRow 3 (576, 5)) :=
  checkedGrade (t := 3) (before := []) z576_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_640 : HasGrade 3 (gradedRow 3 (640, 5)) :=
  checkedGrade (t := 3) (before := []) z640_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1025 : HasGrade 3 (gradedRow 3 (1025, 5)) :=
  checkedGrade (t := 3) (before := []) z1025_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1026 : HasGrade 3 (gradedRow 3 (1026, 5)) :=
  checkedGrade (t := 3) (before := []) z1026_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1028 : HasGrade 3 (gradedRow 3 (1028, 5)) :=
  checkedGrade (t := 3) (before := []) z1028_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1032 : HasGrade 3 (gradedRow 3 (1032, 5)) :=
  checkedGrade (t := 3) (before := []) z1032_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1152 : HasGrade 3 (gradedRow 3 (1152, 5)) :=
  checkedGrade (t := 3) (before := []) z1152_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1536 : HasGrade 3 (gradedRow 3 (1536, 5)) :=
  checkedGrade (t := 3) (before := []) z1536_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2049 : HasGrade 3 (gradedRow 3 (2049, 7)) :=
  checkedGrade (t := 3) (before := []) z2049_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2050 : HasGrade 3 (gradedRow 3 (2050, 7)) :=
  checkedGrade (t := 3) (before := []) z2050_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2052 : HasGrade 3 (gradedRow 3 (2052, 5)) :=
  checkedGrade (t := 3) (before := []) z2052_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2056 : HasGrade 3 (gradedRow 3 (2056, 5)) :=
  checkedGrade (t := 3) (before := []) z2056_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2064 : HasGrade 3 (gradedRow 3 (2064, 5)) :=
  checkedGrade (t := 3) (before := []) z2064_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2112 : HasGrade 3 (gradedRow 3 (2112, 5)) :=
  checkedGrade (t := 3) (before := []) z2112_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2176 : HasGrade 3 (gradedRow 3 (2176, 5)) :=
  checkedGrade (t := 3) (before := []) z2176_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2304 : HasGrade 3 (gradedRow 3 (2304, 7)) :=
  checkedGrade (t := 3) (before := []) z2304_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2560 : HasGrade 3 (gradedRow 3 (2560, 7)) :=
  checkedGrade (t := 3) (before := []) z2560_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_3072 : HasGrade 3 (gradedRow 3 (3072, 7)) :=
  checkedGrade (t := 3) (before := []) z3072_bound (by simp) (by decide +kernel)

def gradePrior3_1 : List (ℕ × ℕ) := [(129, 5), (257, 5), (513, 5), (1025, 5), (2049, 7)]
lemma gradePrior3_1_known : ∀ e ∈ gradePrior3_1, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact g3_129
  · exact g3_257
  · exact g3_513
  · exact g3_1025
  · exact g3_2049

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1 : HasGrade 3 (gradedRow 3 (1, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_1) z1_bound gradePrior3_1_known (by decide +kernel)

def gradePrior3_2 : List (ℕ × ℕ) := [(34, 5), (66, 5), (514, 5), (1026, 5), (2050, 7)]
lemma gradePrior3_2_known : ∀ e ∈ gradePrior3_2, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact g3_34
  · exact g3_66
  · exact g3_514
  · exact g3_1026
  · exact g3_2050

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2 : HasGrade 3 (gradedRow 3 (2, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_2) z2_bound gradePrior3_2_known (by decide +kernel)

def gradePrior3_4 : List (ℕ × ℕ) := [(68, 5), (132, 5), (516, 7), (1028, 5), (2052, 5)]
lemma gradePrior3_4_known : ∀ e ∈ gradePrior3_4, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact g3_68
  · exact g3_132
  · exact g3_516
  · exact g3_1028
  · exact g3_2052

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_4 : HasGrade 3 (gradedRow 3 (4, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_4) z4_bound gradePrior3_4_known (by decide +kernel)

def gradePrior3_8 : List (ℕ × ℕ) := [(40, 5), (72, 5), (264, 5), (136, 6), (1032, 5), (2056, 5)]
lemma gradePrior3_8_known : ∀ e ∈ gradePrior3_8, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_8, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_40
  · exact g3_72
  · exact g3_264
  · exact g3_136
  · exact g3_1032
  · exact g3_2056

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_8 : HasGrade 3 (gradedRow 3 (8, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_8) z8_bound gradePrior3_8_known (by decide +kernel)

def gradePrior3_16 : List (ℕ × ℕ) := [(48, 5), (528, 5), (2064, 5)]
lemma gradePrior3_16_known : ∀ e ∈ gradePrior3_16, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_16, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact g3_48
  · exact g3_528
  · exact g3_2064

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_16 : HasGrade 3 (gradedRow 3 (16, 7)) :=
  checkedGrade (t := 3) (before := gradePrior3_16) z16_bound gradePrior3_16_known (by decide +kernel)

def gradePrior3_32 : List (ℕ × ℕ) := [(40, 5), (34, 5), (48, 5), (96, 5), (288, 5), (544, 6)]
lemma gradePrior3_32_known : ∀ e ∈ gradePrior3_32, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_32, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_40
  · exact g3_34
  · exact g3_48
  · exact g3_96
  · exact g3_288
  · exact g3_544

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_32 : HasGrade 3 (gradedRow 3 (32, 9)) :=
  checkedGrade (t := 3) (before := gradePrior3_32) z32_bound gradePrior3_32_known (by decide +kernel)

def gradePrior3_64 : List (ℕ × ℕ) := [(66, 5), (68, 5), (72, 5), (96, 5), (576, 5), (2112, 5)]
lemma gradePrior3_64_known : ∀ e ∈ gradePrior3_64, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_64, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_66
  · exact g3_68
  · exact g3_72
  · exact g3_96
  · exact g3_576
  · exact g3_2112

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_64 : HasGrade 3 (gradedRow 3 (64, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_64) z64_bound gradePrior3_64_known (by decide +kernel)

def gradePrior3_128 : List (ℕ × ℕ) := [(129, 5), (132, 5), (136, 6), (640, 5), (1152, 5), (2176, 5)]
lemma gradePrior3_128_known : ∀ e ∈ gradePrior3_128, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_128, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_129
  · exact g3_132
  · exact g3_136
  · exact g3_640
  · exact g3_1152
  · exact g3_2176

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_128 : HasGrade 3 (gradedRow 3 (128, 9)) :=
  checkedGrade (t := 3) (before := gradePrior3_128) z128_bound gradePrior3_128_known (by decide +kernel)

def gradePrior3_256 : List (ℕ × ℕ) := [(257, 5), (264, 5), (288, 5), (2304, 7)]
lemma gradePrior3_256_known : ∀ e ∈ gradePrior3_256, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_256, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact g3_257
  · exact g3_264
  · exact g3_288
  · exact g3_2304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_256 : HasGrade 3 (gradedRow 3 (256, 8)) :=
  checkedGrade (t := 3) (before := gradePrior3_256) z256_bound gradePrior3_256_known (by decide +kernel)

def gradePrior3_512 : List (ℕ × ℕ) := [(513, 5), (514, 5), (516, 7), (528, 5), (544, 6), (640, 5), (576, 5), (1536, 5), (2560, 7)]
lemma gradePrior3_512_known : ∀ e ∈ gradePrior3_512, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_512, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_513
  · exact g3_514
  · exact g3_516
  · exact g3_528
  · exact g3_544
  · exact g3_640
  · exact g3_576
  · exact g3_1536
  · exact g3_2560

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_512 : HasGrade 3 (gradedRow 3 (512, 9)) :=
  checkedGrade (t := 3) (before := gradePrior3_512) z512_bound gradePrior3_512_known (by decide +kernel)

def gradePrior3_1024 : List (ℕ × ℕ) := [(1025, 5), (1026, 5), (1028, 5), (1032, 5), (1152, 5), (1536, 5), (3072, 7)]
lemma gradePrior3_1024_known : ∀ e ∈ gradePrior3_1024, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_1024, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_1025
  · exact g3_1026
  · exact g3_1028
  · exact g3_1032
  · exact g3_1152
  · exact g3_1536
  · exact g3_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_1024 : HasGrade 3 (gradedRow 3 (1024, 9)) :=
  checkedGrade (t := 3) (before := gradePrior3_1024) z1024_bound gradePrior3_1024_known (by decide +kernel)

def gradePrior3_2048 : List (ℕ × ℕ) := [(2050, 7), (2049, 7), (2052, 5), (2064, 5), (2056, 5), (2112, 5), (2176, 5), (2304, 7), (2560, 7), (3072, 7)]
lemma gradePrior3_2048_known : ∀ e ∈ gradePrior3_2048, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [gradePrior3_2048, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_2050
  · exact g3_2049
  · exact g3_2052
  · exact g3_2064
  · exact g3_2056
  · exact g3_2112
  · exact g3_2176
  · exact g3_2304
  · exact g3_2560
  · exact g3_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g3_2048 : HasGrade 3 (gradedRow 3 (2048, 10)) :=
  checkedGrade (t := 3) (before := gradePrior3_2048) z2048_bound gradePrior3_2048_known (by decide +kernel)

def chosen3 : List (ℕ × ℕ) := [(136, 6), (516, 7), (544, 6), (2050, 7), (2049, 7), (2304, 7), (2560, 7), (3072, 7), (1, 8), (2, 8), (4, 8), (8, 8), (16, 7), (256, 8), (32, 9), (512, 9), (64, 8), (128, 9), (1024, 9), (2048, 10)]
lemma chosen3_known : ∀ e ∈ chosen3, HasGrade 3 (gradedRow 3 e) := by
  intro e he
  simp only [chosen3, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g3_136
  · exact g3_516
  · exact g3_544
  · exact g3_2050
  · exact g3_2049
  · exact g3_2304
  · exact g3_2560
  · exact g3_3072
  · exact g3_1
  · exact g3_2
  · exact g3_4
  · exact g3_8
  · exact g3_16
  · exact g3_256
  · exact g3_32
  · exact g3_512
  · exact g3_64
  · exact g3_128
  · exact g3_1024
  · exact g3_2048

def gradeRoot3 : List (ℕ × ℕ) := chosen3.map (gradedRow 3)

lemma gradeRoot3Known : ∀ e ∈ gradeRoot3, HasGrade 3 e := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact chosen3_known r hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma gradeRoot3OK : pOk 0 gradeRoot3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_136 : HasGrade 4 (gradedRow 4 (136, 6)) :=
  checkedGrade (t := 4) (before := []) z136_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_516 : HasGrade 4 (gradedRow 4 (516, 7)) :=
  checkedGrade (t := 4) (before := []) z516_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_544 : HasGrade 4 (gradedRow 4 (544, 6)) :=
  checkedGrade (t := 4) (before := []) z544_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2049 : HasGrade 4 (gradedRow 4 (2049, 7)) :=
  checkedGrade (t := 4) (before := []) z2049_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2050 : HasGrade 4 (gradedRow 4 (2050, 7)) :=
  checkedGrade (t := 4) (before := []) z2050_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2304 : HasGrade 4 (gradedRow 4 (2304, 7)) :=
  checkedGrade (t := 4) (before := []) z2304_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2560 : HasGrade 4 (gradedRow 4 (2560, 7)) :=
  checkedGrade (t := 4) (before := []) z2560_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_3072 : HasGrade 4 (gradedRow 4 (3072, 7)) :=
  checkedGrade (t := 4) (before := []) z3072_bound (by simp) (by decide +kernel)

def gradePrior4_1 : List (ℕ × ℕ) := [(2049, 7)]
lemma gradePrior4_1_known : ∀ e ∈ gradePrior4_1, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_2049

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_1 : HasGrade 4 (gradedRow 4 (1, 8)) :=
  checkedGrade (t := 4) (before := gradePrior4_1) z1_bound gradePrior4_1_known (by decide +kernel)

def gradePrior4_2 : List (ℕ × ℕ) := [(2050, 7)]
lemma gradePrior4_2_known : ∀ e ∈ gradePrior4_2, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_2050

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2 : HasGrade 4 (gradedRow 4 (2, 8)) :=
  checkedGrade (t := 4) (before := gradePrior4_2) z2_bound gradePrior4_2_known (by decide +kernel)

def gradePrior4_4 : List (ℕ × ℕ) := [(516, 7)]
lemma gradePrior4_4_known : ∀ e ∈ gradePrior4_4, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_516

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_4 : HasGrade 4 (gradedRow 4 (4, 8)) :=
  checkedGrade (t := 4) (before := gradePrior4_4) z4_bound gradePrior4_4_known (by decide +kernel)

def gradePrior4_8 : List (ℕ × ℕ) := [(136, 6)]
lemma gradePrior4_8_known : ∀ e ∈ gradePrior4_8, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_8, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_136

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_8 : HasGrade 4 (gradedRow 4 (8, 8)) :=
  checkedGrade (t := 4) (before := gradePrior4_8) z8_bound gradePrior4_8_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_16 : HasGrade 4 (gradedRow 4 (16, 7)) :=
  checkedGrade (t := 4) (before := []) z16_bound (by simp) (by decide +kernel)

def gradePrior4_32 : List (ℕ × ℕ) := [(544, 6)]
lemma gradePrior4_32_known : ∀ e ∈ gradePrior4_32, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_32, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_544

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_32 : HasGrade 4 (gradedRow 4 (32, 9)) :=
  checkedGrade (t := 4) (before := gradePrior4_32) z32_bound gradePrior4_32_known (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_64 : HasGrade 4 (gradedRow 4 (64, 8)) :=
  checkedGrade (t := 4) (before := []) z64_bound (by simp) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_128 : HasGrade 4 (gradedRow 4 (128, 9)) :=
  checkedGrade (t := 4) (before := gradePrior4_8) z128_bound gradePrior4_8_known (by decide +kernel)

def gradePrior4_256 : List (ℕ × ℕ) := [(2304, 7)]
lemma gradePrior4_256_known : ∀ e ∈ gradePrior4_256, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_256, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_2304

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_256 : HasGrade 4 (gradedRow 4 (256, 8)) :=
  checkedGrade (t := 4) (before := gradePrior4_256) z256_bound gradePrior4_256_known (by decide +kernel)

def gradePrior4_512 : List (ℕ × ℕ) := [(516, 7), (544, 6), (2560, 7)]
lemma gradePrior4_512_known : ∀ e ∈ gradePrior4_512, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_512, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact g4_516
  · exact g4_544
  · exact g4_2560

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_512 : HasGrade 4 (gradedRow 4 (512, 9)) :=
  checkedGrade (t := 4) (before := gradePrior4_512) z512_bound gradePrior4_512_known (by decide +kernel)

def gradePrior4_1024 : List (ℕ × ℕ) := [(3072, 7)]
lemma gradePrior4_1024_known : ∀ e ∈ gradePrior4_1024, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_1024, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl
  · exact g4_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_1024 : HasGrade 4 (gradedRow 4 (1024, 9)) :=
  checkedGrade (t := 4) (before := gradePrior4_1024) z1024_bound gradePrior4_1024_known (by decide +kernel)

def gradePrior4_2048 : List (ℕ × ℕ) := [(2050, 7), (2049, 7), (2560, 7), (2304, 7), (3072, 7)]
lemma gradePrior4_2048_known : ∀ e ∈ gradePrior4_2048, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [gradePrior4_2048, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact g4_2050
  · exact g4_2049
  · exact g4_2560
  · exact g4_2304
  · exact g4_3072

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma g4_2048 : HasGrade 4 (gradedRow 4 (2048, 10)) :=
  checkedGrade (t := 4) (before := gradePrior4_2048) z2048_bound gradePrior4_2048_known (by decide +kernel)

def chosen4 : List (ℕ × ℕ) := [(516, 7), (2050, 7), (2049, 7), (2560, 7), (2304, 7), (3072, 7), (1, 8), (2, 8), (8, 8), (16, 7), (32, 9), (64, 8), (4, 8), (128, 9), (256, 8), (512, 9), (1024, 9), (2048, 10)]
lemma chosen4_known : ∀ e ∈ chosen4, HasGrade 4 (gradedRow 4 e) := by
  intro e he
  simp only [chosen4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g4_516
  · exact g4_2050
  · exact g4_2049
  · exact g4_2560
  · exact g4_2304
  · exact g4_3072
  · exact g4_1
  · exact g4_2
  · exact g4_8
  · exact g4_16
  · exact g4_32
  · exact g4_64
  · exact g4_4
  · exact g4_128
  · exact g4_256
  · exact g4_512
  · exact g4_1024
  · exact g4_2048

def gradeRoot4 : List (ℕ × ℕ) := chosen4.map (gradedRow 4)

lemma gradeRoot4Known : ∀ e ∈ gradeRoot4, HasGrade 4 e := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact chosen4_known r hr

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma gradeRoot4OK : pOk 0 gradeRoot4 = true := by decide +kernel

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

namespace UnarySplit

noncomputable section

open BinarySearch

def oneNeg (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v : List W) (a : W) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))

def notsPick (p : W → Bool) (f : Nat → Nat → List W → Bool)
    (m g e n z q : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => bif p a && oneNeg f m g e n z q v a then true else ih) r

lemma notsPickFull (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    BinarySearch.nots f m g e n z q v r = notsPick (fun _ => true) f m g e n z q v r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change Bool.rec (motive := fun _ => Bool) (BinarySearch.nots f m g e n z q v r) true (oneNeg f m g e n z q v a) =
      (bif true && oneNeg f m g e n z q v a then true else notsPick (fun _ => true) f m g e n z q v r)
    rw [ih, Bool.true_and, bR]

lemma notsPickSplit (keep p : W → Bool) (f : Nat → Nat → List W → Bool)
    (m g e n z q : Nat) (v r : List W) :
    notsPick keep f m g e n z q v r =
      (notsPick (fun a => keep a && p a) f m g e n z q v r ||
       notsPick (fun a => keep a && !p a) f m g e n z q v r) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have expand (which : W → Bool) : notsPick which f m g e n z q v (a :: r) =
        (bif which a && oneNeg f m g e n z q v a then true else notsPick which f m g e n z q v r) := rfl
    simp only [expand, ih]
    cases keep a <;> cases p a <;> cases oneNeg f m g e n z q v a <;>
      simp

def negMove (p : W → Bool) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => notsPick p (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => BinarySearch.nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length

lemma negMoveFull (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) :
    BinarySearch.mv F l m g k t z v y = negMove (fun _ => true) F l m g k t z v y := by
  simp only [BinarySearch.mv, negMove, notsPickFull]

lemma negMoveSplit (keep p : W → Bool) (F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    negMove keep F l m g k t z v y =
      (negMove (fun a => keep a && p a) F l m g k t z v y ||
       negMove (fun a => keep a && !p a) F l m g k t z v y) := by
  cases t with
  | zero => simp [negMove, prd]
  | succ t =>
    simp only [negMove, prd, bR, ← GradeSplit.condOr, Bool.or_self]
    rw [notsPickSplit keep p]

lemma scanEmpty (r : List X) : scan (fun _ => false) r = false := by
  induction r with
  | nil => rfl
  | cons a r ih => exact ih

lemma pairsEmpty (f : X → X → Bool) (r : List X) : pairsC 0 f r = false := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have no : (fun x : X => Bool.rec (motive := fun _ => Bool) false (f a x) (hb 0 (a.s + x.s))) =
        fun _ => false := by
      funext x
      have hz : hb 0 (a.s + x.s) = false := by simp [hb]; rfl
      rw [hz]
    change Bool.rec (motive := fun _ => Bool) (pairsC 0 f r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (f a x) (hb 0 (a.s + x.s))) r) = false
    rw [no, scanEmpty, ih]

lemma nodeEmpty (F : Nat → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) :
    node F d l m g e n z v (fun f xs => pairsC 0 f (fs xs)) = false := by
  simp only [node, pairsEmpty, bR, Bool.cond_self]

def topPart (keep : W → Bool) (l m g K k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => negMove keep (BinarySearch.look l m g K) l m g k t z v y))
    true (Nat.ble v.length 1)

lemma topPartFull (l m g K k t z : ℕ) (v : List W) :
    BinarySearch.topC l m g K 0 1 k t z v = topPart (fun _ => true) l m g K k t z v := by
  simp only [BinarySearch.topC, topPart, nodeEmpty, negMoveFull, bR, Bool.cond_true,
    Bool.cond_false, Nat.beq_refl]

lemma topPartSplit (keep p : W → Bool) (l m g K k t z : ℕ) (v : List W) :
    topPart keep l m g K k t z v =
      (topPart (fun a => keep a && p a) l m g K k t z v ||
       topPart (fun a => keep a && !p a) l m g K k t z v) := by
  simp only [topPart, bR, ← GradeSplit.condOr, Bool.or_self, ← GradeSplit.tstOr]
  congr 2
  funext y
  exact negMoveSplit keep p _ l m g k t z v y

def startPart (keep : W → Bool) (l m g B K t p : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topPart keep l m g K K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

lemma startPartFull (l m g B K t p : ℕ) (v : List W) :
    BinarySearch.startv l m g B K t p 0 1 v = startPart (fun _ => true) l m g B K t p v := by
  simp only [BinarySearch.startv, startPart, topPartFull]

lemma startPartSplit (keep p : W → Bool) (l m g B K t w : ℕ) (v : List W) :
    startPart keep l m g B K t w v =
      (startPart (fun a => keep a && p a) l m g B K t w v ||
       startPart (fun a => keep a && !p a) l m g B K t w v) := by
  simp only [startPart, child, bR, st_eq, ← GradeSplit.condOr, Bool.or_self, topPartSplit keep p]

def chkPart (keep : W → Bool) (E Q : List (ℕ × ℕ)) (Z K t : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startPart keep l m g B K t p r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

lemma chkPartFull (E Q : List (ℕ × ℕ)) (Z K t : ℕ) :
    BinarySearch.chk E Q Z K t 0 1 = chkPart (fun _ => true) E Q Z K t := by
  simp only [BinarySearch.chk, chkPart, startPartFull]

lemma chkPartSplit (keep p : W → Bool) (E Q : List (ℕ × ℕ)) (Z K t : ℕ) :
    chkPart keep E Q Z K t =
      (chkPart (fun a => keep a && p a) E Q Z K t ||
       chkPart (fun a => keep a && !p a) E Q Z K t) := by
  simp only [chkPart, frc_eq, st_eq, ← GradeSplit.anySubOr, startPartSplit keep p]

end
end UnarySplit

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

def firstSelector (i : ℕ) (w : W) : Bool := Nat.beq (w.s % 11) i

def unaryRemaining (i : ℕ) (w : W) : Bool := Nat.ble i (w.s % 11)

lemma unarySelect (i : ℕ) : (fun w => unaryRemaining i w && firstSelector i w) = firstSelector i := by
  funext w
  apply Bool.eq_iff_iff.2
  simp [unaryRemaining, firstSelector]
  omega

lemma unaryNext (i : ℕ) :
    (fun w => unaryRemaining i w && !firstSelector i w) = unaryRemaining (i + 1) := by
  funext w
  apply Bool.eq_iff_iff.2
  change ((Nat.ble i (w.s % 11) && !((w.s % 11) == i)) = true) ↔ Nat.ble (i + 1) (w.s % 11) = true
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.not_beq_eq_true_eq]
  omega

lemma unaryLast : unaryRemaining 10 = firstSelector 10 := by
  funext w
  have hb := Nat.mod_lt w.s (by decide : 0 < 11)
  apply Bool.eq_iff_iff.2
  simp [unaryRemaining, firstSelector]
  omega

lemma rejectUnaryAt (Q : List (ℕ × ℕ)) (K t i : ℕ)
    (atIndex : UnarySplit.chkPart (firstSelector i) [] Q 0 K t = false)
    (after : UnarySplit.chkPart (unaryRemaining (i + 1)) [] Q 0 K t = false) :
    UnarySplit.chkPart (unaryRemaining i) [] Q 0 K t = false := by
  rw [UnarySplit.chkPartSplit (unaryRemaining i) (firstSelector i), unarySelect, unaryNext, atIndex, after]
  rfl

set_option maxHeartbeats 0 in
lemma rejectUnary (Q : List (ℕ × ℕ)) (K t : ℕ)
    (branches : ∀ i < 11, UnarySplit.chkPart (firstSelector i) [] Q 0 K t = false) :
    BinarySearch.chk [] Q 0 K t 0 1 = false := by
  have cut (d : ℕ) : d ≤ 10 → UnarySplit.chkPart (unaryRemaining (10 - d)) [] Q 0 K t = false := by
    induction d with
    | zero =>
      intro _
      change UnarySplit.chkPart (unaryRemaining 10) [] Q 0 K t = false
      rw [unaryLast]
      exact branches 10 (by decide)
    | succ d ih =>
      intro le
      apply rejectUnaryAt Q K t _ (branches _ (by omega))
      have eq : 10 - (d + 1) + 1 = 10 - d := by omega
      rw [eq]
      exact ih (by omega)
  have eq : unaryRemaining 0 = (fun _ => true) := by
    funext w
    exact Nat.ble_eq_true_of_le (Nat.zero_le _)
  rw [UnarySplit.chkPartFull, ← eq]
  exact cut 10 (by decide)

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 6 → Bool) : Bool := (((((((((((x 0 && x 1) && x 2) || ((x 0 && x 2) && x 3)) || ((x 1 && x 2) && x 3)) || ((x 0 && x 1) && x 4)) || ((x 0 && x 2) && x 4)) || ((x 2 && x 3) && x 4)) || ((x 0 && x 1) && x 5)) || (((x 1 && x 2) && x 4) && x 5)) || (((x 0 && x 3) && x 4) && x 5)) || (((x 1 && x 3) && x 4) && x 5))
def EF : ℕ := (((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridgeGeneral (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩)
    (hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) gates.length (C (mz 0) (WZ [] 0)) := by
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD ⟨o, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276676744 * 2 ^ 32 + 4171817088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.and, [3, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [18, 17]⟩], 19⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witness_size : witness.size = 14 := rfl

end sixin

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

private lemma lookupWord {w : List ℕ} {a : ℕ} (ha : a ∈ w) : ∃ i < w.length, w.getD i 0 = a := by
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i,hi,by rw [List.getD_eq_getElem _ _ hi,read]⟩

private lemma buildMono {m T q t : ℕ} {S : Finset ℕ} (l : Live Z0 m T q t S) :
    t = 0 → ∀ w : List ℕ, (∀ a ∈ S, a ∈ w) → ∃ D : Circuit,
      Monotone2 D ∧ D.size ≤ q ∧ (ex m D.gates w).getD D.output 0 = T := by
  induction l with
  | stop =>
    intro _ w haveW
    obtain ⟨i,_,read⟩ := lookupWord (haveW T (by simp))
    exact ⟨⟨[],i⟩,by simp [Monotone2],by simp [Circuit.size],read⟩
  | un _ _ =>
    intro eq
    omega
  | @bi k t d a b U _ _ _ ih =>
    intro eq w read
    obtain ⟨i,_,ia⟩ := lookupWord (read a (by simp))
    obtain ⟨j,_,jb⟩ := lookupWord (read b (by simp))
    let g : Gate := ⟨(if d then GateOp.or else GateOp.and),[i,j]⟩
    have adds : gv m w g = op d a b := by
      cases d
      · change w.getD i 0 &&& w.getD j 0 = a &&& b
        rw [ia,jb]
      · change w.getD i 0 ||| w.getD j 0 = a ||| b
        rw [ia,jb]
    have saved : ∀ x ∈ insert (op d a b) U, x ∈ w ++ [gv m w g] := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact List.mem_append_right _ (by simp [h,adds])
      · exact List.mem_append_left _ (read x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    obtain ⟨⟨gs,o⟩,mono,size,value⟩ := ih eq (w ++ [gv m w g]) saved
    refine ⟨⟨g::gs,o⟩,?_,?_,value⟩
    · intro h hg
      rcases List.mem_cons.mp hg with same | known
      · subst h
        cases d <;> simp [g]
      · exact mono h known
    · simpa [Circuit.size] using Nat.succ_le_succ size

private def evalGate (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map (fun i => w.getD i false))

private lemma opMonotone (g : Gate) (w v : List Bool)
    (ho : g.op = GateOp.and ∨ g.op = GateOp.or) (read : ∀ i, w.getD i false = true → v.getD i false = true) :
    evalGate g w = true → evalGate g v = true := by
  rcases ho with hop | hop
  · simp only [evalGate,hop,GateOp.eval,List.all_eq_true,List.mem_map]
    intro all a ha
    obtain ⟨i,hi,rfl⟩ := ha
    exact read i (all _ ⟨i,hi,rfl⟩)
  · simp only [evalGate,hop,GateOp.eval,List.any_eq_true,List.mem_map]
    rintro ⟨a,⟨i,hi,rfl⟩,ah⟩
    exact ⟨v.getD i false,⟨i,hi,rfl⟩,read i ah⟩

private lemma readSnoc {w v : List Bool} (len : w.length = v.length)
    (read : ∀ i, w.getD i false = true → v.getD i false = true) {x y : Bool} (xy : x = true → y = true) :
    ∀ i, (w++[x]).getD i false = true → (v++[y]).getD i false = true := by
  intro i
  by_cases hi : i < w.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (by simpa [←len] using hi)]
    exact read i
  · have hi' : ¬ i < v.length := by rwa [←len]
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),len]
    cases (i-v.length) with
    | zero => simpa using xy
    | succ k => simp

private lemma readFold (gs : List Gate) (w v : List Bool) (len : w.length = v.length)
    (facts : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (read : ∀ i, w.getD i false = true → v.getD i false = true) :
    ∀ i, (gs.foldl (fun a g => a ++ [evalGate g a]) w).getD i false = true →
      (gs.foldl (fun a g => a ++ [evalGate g a]) v).getD i false = true := by
  induction gs generalizing w v with
  | nil => exact read
  | cons g gs ih =>
    apply ih _ _ (by simp [len]) (fun e he => facts e (List.mem_cons_of_mem _ he))
    exact readSnoc len read (opMonotone g w v (facts g (by simp)) read)

private lemma monoEval (D : Circuit) (mono : Monotone2 D) (x y : Fin 6 → Bool)
    (h : ∀ i, x i = true → y i = true) : D.eval (List.ofFn x) = true → D.eval (List.ofFn y) = true := by
  refine readFold D.gates (List.ofFn x) (List.ofFn y) (by simp) (fun g hg => (mono g hg).1) ?_ D.output
  intro i
  by_cases hi : i < 6
  · have lenX : i < (List.ofFn x).length := by simpa using hi
    have lenY : i < (List.ofFn y).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ lenX,List.getD_eq_getElem _ _ lenY,List.getElem_ofFn,List.getElem_ofFn]
    exact h ⟨i,hi⟩
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp

def point (b : ℕ) : Fin 6 → Bool := fun i => (rawP.getD i.val 0).testBit b

def coversAt : List ℕ := [0, 405, 405, 405, 406, 406, 407, 1, 408, 408, 408, 408, 416, 18, 35, 1, 409, 410, 409, 54, 409, 71, 409, 1, 410, 410, 411, 54, 94, 18, 35, 1, 412, 412, 413, 116, 412, 412, 413, 1, 414, 414, 415, 116, 416, 18, 35, 1, 417, 417, 418, 54, 419, 71, 155, 1, 420, 169, 183, 54, 94, 18, 35, 1]

def sampleFor (x : Fin 6 → Bool) : ℕ := coversAt.getD (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma coverValid : ∀ x : Fin 6 → Bool,
    (mz 0).testBit (sampleFor x) = true ∧ target (point (sampleFor x)) = target x ∧
    if target x then (∀ i, point (sampleFor x) i = true → x i = true)
    else (∀ i, x i = true → point (sampleFor x) i = true) := by decide +kernel

theorem fromMonotoneLive {q : ℕ} {S : Finset ℕ} (contained : (S : Set ℕ) ⊆ WZ [] 0)
    (l : Live Z0 (mz 0) (tz 0) q 0 S) : ∃ D : Circuit,
      Monotone2 D ∧ D.size ≤ q ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  let init := rawP.map (fun x => x &&& mz 0)
  have hwrap : ∀ s ∈ S, s ∈ init := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := contained hs
    simp only [rawL,List.map_nil,List.append_nil] at hw
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  obtain ⟨D,mono,size,wordEq⟩ := buildMono l rfl init hwrap
  have fit : FanInTwo D := by
    intro g hg
    obtain ⟨op,arity⟩ := mono g hg
    exact ⟨op.elim Or.inl (fun q => Or.inr (Or.inl q)),arity⟩
  have each (b : ℕ) (hb : (mz 0).testBit b = true) : D.eval (List.ofFn (point b)) = target (point b) := by
    have hinit : init.map (fun n => n.testBit b) = List.ofFn (point b) := by
      simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hb,Bool.and_true,point]
      exact (row_list b).symm
    have hb' := congrArg (fun n : Nat => n.testBit b) wordEq
    rw [← getD_map,ex_bit (mz 0) hb D.gates init fit,hinit] at hb'
    change D.eval (List.ofFn (point b)) = (tz 0).testBit b at hb'
    rw [hb',← EF_ok,Nat.testBit_and,hb,Bool.and_true, f_bit, f_target]
    rfl
  refine ⟨D,mono,size,fun x => ?_⟩
  obtain ⟨valid,eq,order⟩ := coverValid x
  have correct := (each (sampleFor x) valid).trans eq
  cases status : target x with
  | false =>
    simp only [status,Bool.false_eq_true,if_false] at order correct
    cases read : D.eval (List.ofFn x)
    · rfl
    · exact Bool.noConfusion (correct.symm.trans (monoEval D mono _ _ order read))
  | true =>
    simp only [status,if_true] at order correct
    exact monoEval D mono _ _ order correct

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Wires := C (mz 0) (WZ [] 0)

def exactMono (s : ℕ) : Prop :=
  ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x

def SignedChecks : Prop :=
  ∀ (q t : ℕ) (S : Finset ℕ), q ≤ 13 → 1 ≤ t → t < 14 →
    (S : Set ℕ) ⊆ WZ [] 0 → Live Z0 (mz 0) (tz 0) q t S →
    (∀ j < q, ¬ Sol Z0 (mz 0) (tz 0) j Wires) → False

theorem resultOfSignedChecks (checks : SignedChecks) (s : ℕ) (given : HasCircuitSize 6 target s) : exactMono s := by
  classical
  by_cases big : 14 ≤ s
  · exact ⟨witness,witness_mono,by simpa only [witness_size] using big,witness_eval⟩
  by_cases found : exactMono s
  · exact found
  exfalso
  obtain ⟨⟨gates,o⟩,fit,size,evaluates⟩ := given
  have computes : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = f x :=
    fun x => (evaluates x).trans (f_target x).symm
  have sol := bridgeGeneral gates o fit computes
  have finite : ∃ q, Sol Z0 (mz 0) (tz 0) q Wires := ⟨_,sol⟩
  let best := Nat.find finite
  have lower : ∀ j < best, ¬ Sol Z0 (mz 0) (tz 0) j Wires := fun j hj => Nat.find_min finite hj
  have atMost : best ≤ gates.length := Nat.find_min' finite sol
  have least : Sol Z0 (mz 0) (tz 0) best Wires := Nat.find_spec finite
  obtain ⟨q,qLe,t,S,contained,live⟩ := least.live
  have qGe : best ≤ q := Nat.find_min' finite (live.sol.mono le_rfl contained)
  have qEq : q = best := le_antisymm qLe qGe
  subst q
  have qLe : best ≤ s := atMost.trans size
  have hm : Min Z0 (mz 0) (tz 0) best t S := by
    refine ⟨live,fun j hj smaller => lower j hj (smaller.mono le_rfl ?_)⟩
    rintro x (hs | hs)
    · exact contained hs
    · exact Or.inr hs
  have hmask : ∀ x ∈ S, x &&& mz 0 = x := by
    intro x hx
    rcases contained hx with ⟨w, _, rfl⟩ | hc
    · rw [Nat.and_assoc,Nat.and_self]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl <;> simp only [Nat.zero_and,Nat.and_self]
  have targetMasked : tz 0 &&& mz 0 = tz 0 := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have targetNonzero : tz 0 ≠ 0 := by decide +kernel
  have targetNonfull : tz 0 ≠ mz 0 := by decide +kernel
  obtain ⟨zero,full⟩ := hm.proper targetMasked targetNonzero targetNonfull hmask
  have proper : (S : Set ℕ) ⊆ WZ [] 0 := by
    intro x hx
    rcases contained hx with hs | hc
    · exact hs
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · exact (zero hx).elim
      · exact (full hx).elim
  by_cases tZero : t=0
  · subst t
    obtain ⟨D,hm,hs,he⟩ := fromMonotoneLive proper live
    exact found ⟨D,hm,hs.trans qLe,he⟩
  · have nNot := hm.size.2
    exact checks best t S (by omega) (by omega) (by omega) proper live lower

end PEqualNP.Outside.L_meta_48603

namespace PEqualNP.Outside.L_meta_48603

def rootResidue (n i : ℕ) (a b : X) : Bool :=
  Nat.beq (Nat.mod (Nat.mod (a.s + b.s) MM) n) i

def anyPair (_ _ : X) : Bool := true

def rootMasks : List (ℕ × ℕ) := [(576544279011970165088697343, 0), (1024, 0), (16384, 0), (17179869184, 0), (274877906944, 0), (4503599627370496, 0), (144115188075855872, 0), (37778931862957161709568, 0), (75557863725914323419136, 0), (1208925819614629174706176, 0), (2417851639229258349412352, 0), (38685626227668133590597632, 0), (0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma rootMasksCover : mFull rootMasks = true := by decide +kernel

def rootRest1 (a b : X) : Bool := anyPair a b && !rootResidue 4 1 a b
def rootRest2 (a b : X) : Bool := rootRest1 a b && !rootResidue 4 2 a b

def secondCase0 (a b : X) : Bool := rootRest2 a b && !rootResidue 4 3 a b
def secondCase1 (a b : X) : Bool := anyPair a b && rootResidue 4 1 a b
def secondCase2 (a b : X) : Bool := rootRest1 a b && rootResidue 4 2 a b
def secondCase3 (a b : X) : Bool := rootRest2 a b && rootResidue 4 3 a b

lemma rejectFour {bit : Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (c0 : GradeSplit.chkOpPart secondCase0 true bit E Q Z K t H ph = false)
    (c1 : GradeSplit.chkOpPart secondCase1 false bit E Q Z K t H ph = false)
    (c2 : GradeSplit.chkOpPart secondCase2 false bit E Q Z K t H ph = false)
    (c3 : GradeSplit.chkOpPart secondCase3 false bit E Q Z K t H ph = false) :
    GradeSplit.chkOp bit E Q Z K t H ph = false := by
  have h2 : GradeSplit.chkOpPart rootRest2 true bit E Q Z K t H ph = false :=
    (GradeSplit.chkOpPartSplit rootRest2 (rootResidue 4 3) true bit E Q Z K t H ph).trans
      ((congrArg₂ Bool.or c3 c0).trans rfl)
  have h1 : GradeSplit.chkOpPart rootRest1 true bit E Q Z K t H ph = false :=
    (GradeSplit.chkOpPartSplit rootRest1 (rootResidue 4 2) true bit E Q Z K t H ph).trans
      ((congrArg₂ Bool.or c2 h2).trans rfl)
  have h0 : GradeSplit.chkOpPart anyPair true bit E Q Z K t H ph = false :=
    (GradeSplit.chkOpPartSplit anyPair (rootResidue 4 1) true bit E Q Z K t H ph).trans
      ((congrArg₂ Bool.or c1 h1).trans rfl)
  exact (GradeSplit.chkOpPartFull bit E Q Z K t H ph).symm.trans h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_0 : BinarySearch.chk [] gradeRoot1 0 13 1 576544279011970165088697343 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_1 : BinarySearch.chk [] gradeRoot1 0 13 1 1024 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_2 : BinarySearch.chk [] gradeRoot1 0 13 1 16384 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_3 : BinarySearch.chk [] gradeRoot1 0 13 1 17179869184 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_4 : BinarySearch.chk [] gradeRoot1 0 13 1 274877906944 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_5 : BinarySearch.chk [] gradeRoot1 0 13 1 4503599627370496 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_6 : BinarySearch.chk [] gradeRoot1 0 13 1 144115188075855872 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_7 : BinarySearch.chk [] gradeRoot1 0 13 1 37778931862957161709568 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_8 : BinarySearch.chk [] gradeRoot1 0 13 1 75557863725914323419136 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_9 : BinarySearch.chk [] gradeRoot1 0 13 1 1208925819614629174706176 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_10 : BinarySearch.chk [] gradeRoot1 0 13 1 2417851639229258349412352 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_11 : BinarySearch.chk [] gradeRoot1 0 13 1 38685626227668133590597632 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n0 : UnarySplit.chkPart (firstSelector 0) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n1 : UnarySplit.chkPart (firstSelector 1) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n2 : UnarySplit.chkPart (firstSelector 2) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n3 : UnarySplit.chkPart (firstSelector 3) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n4 : UnarySplit.chkPart (firstSelector 4) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n5 : UnarySplit.chkPart (firstSelector 5) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n6 : UnarySplit.chkPart (firstSelector 6) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n7 : UnarySplit.chkPart (firstSelector 7) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n8 : UnarySplit.chkPart (firstSelector 8) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n9 : UnarySplit.chkPart (firstSelector 9) [] gradeRoot1 0 13 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed1_12n10 : UnarySplit.chkPart (firstSelector 10) [] gradeRoot1 0 13 1 = false := by decide +kernel

lemma signed1_12 : BinarySearch.chk [] gradeRoot1 0 13 1 0 1 = false := by
  apply rejectUnary gradeRoot1 13 1
  intro j hj
  interval_cases j
  · exact signed1_12n0
  · exact signed1_12n1
  · exact signed1_12n2
  · exact signed1_12n3
  · exact signed1_12n4
  · exact signed1_12n5
  · exact signed1_12n6
  · exact signed1_12n7
  · exact signed1_12n8
  · exact signed1_12n9
  · exact signed1_12n10

lemma signedCases1 : ∀ p ∈ rootMasks, BinarySearch.chk [] gradeRoot1 0 13 1 p.1 p.2 = false := by
  intro p hp
  simp only [rootMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed1_0
  · exact signed1_1
  · exact signed1_2
  · exact signed1_3
  · exact signed1_4
  · exact signed1_5
  · exact signed1_6
  · exact signed1_7
  · exact signed1_8
  · exact signed1_9
  · exact signed1_10
  · exact signed1_11
  · exact signed1_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_0 : BinarySearch.chk [] gradeRoot2 0 13 2 576544279011970165088697343 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_1_0 : GradeSplit.chkOp false [] gradeRoot2 0 13 2 1024 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_1_1 : GradeSplit.chkOp true [] gradeRoot2 0 13 2 1024 0 = false := by decide +kernel

lemma signed2_1 : BinarySearch.chk [] gradeRoot2 0 13 2 1024 0 = false :=
  (GradeSplit.chkOpOr [] gradeRoot2 0 13 2 1024 0).trans
    ((congrArg₂ Bool.or signed2_1_0 signed2_1_1).trans rfl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_2 : BinarySearch.chk [] gradeRoot2 0 13 2 16384 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_3 : BinarySearch.chk [] gradeRoot2 0 13 2 17179869184 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_4 : BinarySearch.chk [] gradeRoot2 0 13 2 274877906944 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_5_0 : GradeSplit.chkOp false [] gradeRoot2 0 13 2 4503599627370496 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_5_1 : GradeSplit.chkOp true [] gradeRoot2 0 13 2 4503599627370496 0 = false := by decide +kernel

lemma signed2_5 : BinarySearch.chk [] gradeRoot2 0 13 2 4503599627370496 0 = false :=
  (GradeSplit.chkOpOr [] gradeRoot2 0 13 2 4503599627370496 0).trans
    ((congrArg₂ Bool.or signed2_5_0 signed2_5_1).trans rfl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_6 : BinarySearch.chk [] gradeRoot2 0 13 2 144115188075855872 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_7 : BinarySearch.chk [] gradeRoot2 0 13 2 37778931862957161709568 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_8 : BinarySearch.chk [] gradeRoot2 0 13 2 75557863725914323419136 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_9 : BinarySearch.chk [] gradeRoot2 0 13 2 1208925819614629174706176 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_10 : BinarySearch.chk [] gradeRoot2 0 13 2 2417851639229258349412352 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_11 : BinarySearch.chk [] gradeRoot2 0 13 2 38685626227668133590597632 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n0 : UnarySplit.chkPart (firstSelector 0) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n1 : UnarySplit.chkPart (firstSelector 1) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n2 : UnarySplit.chkPart (firstSelector 2) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n3 : UnarySplit.chkPart (firstSelector 3) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n4 : UnarySplit.chkPart (firstSelector 4) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n5 : UnarySplit.chkPart (firstSelector 5) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n6 : UnarySplit.chkPart (firstSelector 6) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n7 : UnarySplit.chkPart (firstSelector 7) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n8 : UnarySplit.chkPart (firstSelector 8) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n9 : UnarySplit.chkPart (firstSelector 9) [] gradeRoot2 0 13 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed2_12n10 : UnarySplit.chkPart (firstSelector 10) [] gradeRoot2 0 13 2 = false := by decide +kernel

lemma signed2_12 : BinarySearch.chk [] gradeRoot2 0 13 2 0 1 = false := by
  apply rejectUnary gradeRoot2 13 2
  intro j hj
  interval_cases j
  · exact signed2_12n0
  · exact signed2_12n1
  · exact signed2_12n2
  · exact signed2_12n3
  · exact signed2_12n4
  · exact signed2_12n5
  · exact signed2_12n6
  · exact signed2_12n7
  · exact signed2_12n8
  · exact signed2_12n9
  · exact signed2_12n10

lemma signedCases2 : ∀ p ∈ rootMasks, BinarySearch.chk [] gradeRoot2 0 13 2 p.1 p.2 = false := by
  intro p hp
  simp only [rootMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed2_0
  · exact signed2_1
  · exact signed2_2
  · exact signed2_3
  · exact signed2_4
  · exact signed2_5
  · exact signed2_6
  · exact signed2_7
  · exact signed2_8
  · exact signed2_9
  · exact signed2_10
  · exact signed2_11
  · exact signed2_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_0 : BinarySearch.chk [] gradeRoot3 0 13 3 576544279011970165088697343 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_1 : BinarySearch.chk [] gradeRoot3 0 13 3 1024 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_2 : BinarySearch.chk [] gradeRoot3 0 13 3 16384 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_3 : BinarySearch.chk [] gradeRoot3 0 13 3 17179869184 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_4 : BinarySearch.chk [] gradeRoot3 0 13 3 274877906944 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_5 : BinarySearch.chk [] gradeRoot3 0 13 3 4503599627370496 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_6 : BinarySearch.chk [] gradeRoot3 0 13 3 144115188075855872 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_7 : BinarySearch.chk [] gradeRoot3 0 13 3 37778931862957161709568 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_8 : BinarySearch.chk [] gradeRoot3 0 13 3 75557863725914323419136 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_9 : BinarySearch.chk [] gradeRoot3 0 13 3 1208925819614629174706176 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_10 : BinarySearch.chk [] gradeRoot3 0 13 3 2417851639229258349412352 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_11 : BinarySearch.chk [] gradeRoot3 0 13 3 38685626227668133590597632 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n0 : UnarySplit.chkPart (firstSelector 0) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n1 : UnarySplit.chkPart (firstSelector 1) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n2 : UnarySplit.chkPart (firstSelector 2) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n3 : UnarySplit.chkPart (firstSelector 3) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n4 : UnarySplit.chkPart (firstSelector 4) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n5 : UnarySplit.chkPart (firstSelector 5) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n6 : UnarySplit.chkPart (firstSelector 6) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n7 : UnarySplit.chkPart (firstSelector 7) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n8 : UnarySplit.chkPart (firstSelector 8) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n9 : UnarySplit.chkPart (firstSelector 9) [] gradeRoot3 0 13 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed3_12n10 : UnarySplit.chkPart (firstSelector 10) [] gradeRoot3 0 13 3 = false := by decide +kernel

lemma signed3_12 : BinarySearch.chk [] gradeRoot3 0 13 3 0 1 = false := by
  apply rejectUnary gradeRoot3 13 3
  intro j hj
  interval_cases j
  · exact signed3_12n0
  · exact signed3_12n1
  · exact signed3_12n2
  · exact signed3_12n3
  · exact signed3_12n4
  · exact signed3_12n5
  · exact signed3_12n6
  · exact signed3_12n7
  · exact signed3_12n8
  · exact signed3_12n9
  · exact signed3_12n10

lemma signedCases3 : ∀ p ∈ rootMasks, BinarySearch.chk [] gradeRoot3 0 13 3 p.1 p.2 = false := by
  intro p hp
  simp only [rootMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed3_0
  · exact signed3_1
  · exact signed3_2
  · exact signed3_3
  · exact signed3_4
  · exact signed3_5
  · exact signed3_6
  · exact signed3_7
  · exact signed3_8
  · exact signed3_9
  · exact signed3_10
  · exact signed3_11
  · exact signed3_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_0 : BinarySearch.chk [] gradeRoot4 0 13 4 576544279011970165088697343 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_1 : BinarySearch.chk [] gradeRoot4 0 13 4 1024 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_2 : BinarySearch.chk [] gradeRoot4 0 13 4 16384 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_3 : BinarySearch.chk [] gradeRoot4 0 13 4 17179869184 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_4 : BinarySearch.chk [] gradeRoot4 0 13 4 274877906944 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_5 : BinarySearch.chk [] gradeRoot4 0 13 4 4503599627370496 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_6 : BinarySearch.chk [] gradeRoot4 0 13 4 144115188075855872 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_7 : BinarySearch.chk [] gradeRoot4 0 13 4 37778931862957161709568 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_8 : BinarySearch.chk [] gradeRoot4 0 13 4 75557863725914323419136 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_9 : BinarySearch.chk [] gradeRoot4 0 13 4 1208925819614629174706176 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_10 : BinarySearch.chk [] gradeRoot4 0 13 4 2417851639229258349412352 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_11 : BinarySearch.chk [] gradeRoot4 0 13 4 38685626227668133590597632 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n0 : UnarySplit.chkPart (firstSelector 0) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n1 : UnarySplit.chkPart (firstSelector 1) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n2 : UnarySplit.chkPart (firstSelector 2) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n3 : UnarySplit.chkPart (firstSelector 3) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n4 : UnarySplit.chkPart (firstSelector 4) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n5 : UnarySplit.chkPart (firstSelector 5) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n6 : UnarySplit.chkPart (firstSelector 6) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n7 : UnarySplit.chkPart (firstSelector 7) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n8 : UnarySplit.chkPart (firstSelector 8) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n9 : UnarySplit.chkPart (firstSelector 9) [] gradeRoot4 0 13 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed4_12n10 : UnarySplit.chkPart (firstSelector 10) [] gradeRoot4 0 13 4 = false := by decide +kernel

lemma signed4_12 : BinarySearch.chk [] gradeRoot4 0 13 4 0 1 = false := by
  apply rejectUnary gradeRoot4 13 4
  intro j hj
  interval_cases j
  · exact signed4_12n0
  · exact signed4_12n1
  · exact signed4_12n2
  · exact signed4_12n3
  · exact signed4_12n4
  · exact signed4_12n5
  · exact signed4_12n6
  · exact signed4_12n7
  · exact signed4_12n8
  · exact signed4_12n9
  · exact signed4_12n10

lemma signedCases4 : ∀ p ∈ rootMasks, BinarySearch.chk [] gradeRoot4 0 13 4 p.1 p.2 = false := by
  intro p hp
  simp only [rootMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed4_0
  · exact signed4_1
  · exact signed4_2
  · exact signed4_3
  · exact signed4_4
  · exact signed4_5
  · exact signed4_6
  · exact signed4_7
  · exact signed4_8
  · exact signed4_9
  · exact signed4_10
  · exact signed4_11
  · exact signed4_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed5 : chk [] rt 0 13 5 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed6 : chk [] rt 0 13 6 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed7 : chk [] rt 0 13 7 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed8 : chk [] rt 0 13 8 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed9 : chk [] rt 0 13 9 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed10 : chk [] rt 0 13 10 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed11 : chk [] rt 0 13 11 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed12 : chk [] rt 0 13 12 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma signed13 : chk [] rt 0 13 13 FF 1 = false := by decide +kernel

lemma signedChecks : SignedChecks := by
  intro q t S budget ht ht' sw hl lower
  interval_cases t
  · exact BinarySearch.rejectMinimum (L := 14) gradeRoot1OK (by decide) (by omega)
      gradeRoot1Known sw hl lower rootMasks rootMasksCover signedCases1
  · exact BinarySearch.rejectMinimum (L := 14) gradeRoot2OK (by decide) (by omega)
      gradeRoot2Known sw hl lower rootMasks rootMasksCover signedCases2
  · exact BinarySearch.rejectMinimum (L := 14) gradeRoot3OK (by decide) (by omega)
      gradeRoot3Known sw hl lower rootMasks rootMasksCover signedCases3
  · exact BinarySearch.rejectMinimum (L := 14) gradeRoot4OK (by decide) (by omega)
      gradeRoot4Known sw hl lower rootMasks rootMasksCover signedCases4
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed5))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed6))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed7))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed8))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed9))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed10))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed11))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed12))
  · exact imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) rt_known
      (by omega) (fun _ hx => Or.inl (sw hx)) hl lower (.inr (one signed13))

end PEqualNP.Outside.L_meta_48603

theorem PEqualNP.Outside.L_meta_48603 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676744 * 2 ^ 32 + 4171817088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676744 * 2 ^ 32 + 4171817088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_48603.resultOfSignedChecks PEqualNP.Outside.L_meta_48603.signedChecks

