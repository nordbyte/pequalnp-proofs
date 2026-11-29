import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61177

namespace Wall

open Classical
open scoped BigOperators

noncomputable section

abbrev Pin (p : ℕ) := Fin (p + 1)

def relax {A : Type} (R : A → A → ℕ) (k : A) (i j : A) : ℕ :=
  min (R i j) (R i k + R k j)

private lemma fold_le {A : Type} (L : List A) (R : A → A → ℕ) (i j : A) :
    L.foldl relax R i j ≤ R i j := by
  induction L generalizing R with
  | nil => exact le_rfl
  | cons k L ih => exact (ih (relax R k)).trans (min_le_left _ _)

private lemma fold_lower {A : Type} (Q : A → A → ℕ)
    (triangle : ∀ i k j, Q i j ≤ Q i k + Q k j) (L : List A) (R : A → A → ℕ)
    (below : ∀ i j, Q i j ≤ R i j) : ∀ i j, Q i j ≤ L.foldl relax R i j := by
  induction L generalizing R with
  | nil => exact below
  | cons k L ih =>
    apply ih
    intro i j
    exact le_min (below i j) ((triangle i k j).trans (Nat.add_le_add (below i k) (below k j)))

def cost {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n) (i j : Pin p) :=
  G.dist (tip i) (tip j) / 6

def close {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n)
    (E : SimpleGraph (Pin p)) : Pin p → Pin p → ℕ :=
  (List.finRange (p+1)).foldl relax
    (fun i j => if i = j then 0 else if E.Adj i j then cost G tip i j else n+1)

abbrev metric {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n) := close G tip ⊤

def gap {A : Type} (h : A → ℤ) (i j : A) : ℕ := (h j - h i).natAbs

lemma gap_triangle {A : Type} (h : A → ℤ) (i k j : A) : gap h i j ≤ gap h i k + gap h k j := by
  unfold gap
  rw [show h j - h i = (h k - h i) + (h j - h k) by ring]
  exact Int.natAbs_add_le _ _

@[simp] lemma gap_self {A : Type} (h : A → ℤ) (i : A) : gap h i i = 0 := by simp [gap]

lemma gap_comm {A : Type} (h : A → ℤ) (i j : A) : gap h i j = gap h j i := by
  unfold gap
  rw [← Int.natAbs_neg, neg_sub]

lemma gap_eq_zero {A : Type} {h : A → ℤ} {i j : A} (eq : gap h i j = 0) : h i = h j := by
  unfold gap at eq
  have := Int.natAbs_eq_zero.mp eq
  omega

lemma metric_le_cost {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n) (i j : Pin p) :
    metric G tip i j ≤ cost G tip i j := by
  apply (fold_le _ _ _ _).trans
  by_cases eq : i = j
  · subst j; simp [cost]
  · simp [eq, SimpleGraph.top_adj, cost]

@[simp] lemma metric_self {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n) (i : Pin p) :
    metric G tip i i = 0 := by
  have h := metric_le_cost G tip i i
  simp [cost] at h
  exact h

lemma connected_dist_le {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) (x y : Fin n) :
    G.dist x y ≤ n := by
  obtain ⟨w, hp, hl⟩ := hc.exists_path_of_dist x y
  have h := hp.length_lt_natCard
  rw [hl, Nat.card_fin] at h
  omega

lemma metric_le_n {n p : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (tip : Pin p → Fin n) (i j : Pin p) : metric G tip i j ≤ n := by
  exact (metric_le_cost G tip i j).trans ((Nat.div_le_self _ _).trans (connected_dist_le hc _ _))

lemma le_metric_of_cost {n p : ℕ} {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n}
    {h : Pin p → ℤ} (hl : ∀ i j, gap h i j ≤ cost G tip i j) : ∀ i j, gap h i j ≤ metric G tip i j := by
  apply fold_lower (gap h) (gap_triangle h)
  intro i j
  by_cases eq : i = j
  · subst j; simp
  · simpa [eq, SimpleGraph.top_adj] using hl i j

lemma metric_of_edges {n p : ℕ} {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n} (hc : G.Connected)
    {E : SimpleGraph (Pin p)} (hclose : ∀ i j, close G tip E i j = metric G tip i j)
    {h : Pin p → ℤ} (he : ∀ i j, E.Adj i j → gap h i j ≤ metric G tip i j) :
    ∀ i j, gap h i j ≤ metric G tip i j := by
  let Q := fun i j => min (gap h i j) (n+1)
  have tri (i k j) : Q i j ≤ Q i k + Q k j := by
    dsimp [Q]
    have htri := gap_triangle h i k j
    simp only [min_def]
    split <;> split <;> split <;> omega
  have hb : ∀ i j, Q i j ≤ close G tip E i j := by
    apply fold_lower Q tri
    intro i j
    by_cases eq : i = j
    · subst j; simp [Q]
    · by_cases adj : E.Adj i j
      · simpa only [Q, if_neg eq, if_pos adj] using (min_le_left (gap h i j) (n+1)).trans ((he i j adj).trans (metric_le_cost G tip i j))
      · simpa only [Q, if_neg eq, if_neg adj] using min_le_right (gap h i j) (n+1)
  intro i j
  have hh := hb i j
  rw [hclose i j] at hh
  have hn := metric_le_n hc tip i j
  dsimp [Q] at hh
  omega

lemma walk_gap {A : Type} {G : SimpleGraph A} {H : A → ℤ}
    (edge : ∀ x y, G.Adj x y → |H x - H y| = 1) {x y : A} (w : G.Walk x y) : gap H x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x z y adj w ih =>
    have he := edge x z adj
    have he' : gap H x z = 1 := by
      rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at he
      rw [gap_comm, gap]
      rcases he with he | he <;> simp [he]
    simpa [he', Nat.add_comm] using (gap_triangle H x z y).trans (Nat.add_le_add_left ih (gap H x z))

lemma pin_cost_of_height {n p : ℕ} {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n}
    (hc : G.Connected) {h : Pin p → ℤ} {H : Fin n → ℤ}
    (ed : ∀ x y, G.Adj x y → |H x - H y| = 1) (pins : ∀ a, H (tip a) = 6*h a) :
    ∀ i j, gap h i j ≤ cost G tip i j := by
  intro i j
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip i) (tip j)
  have hh := walk_gap ed w
  unfold gap at hh
  rw [hw, pins i, pins j, ← mul_sub, Int.natAbs_mul] at hh
  change 6 * gap h i j ≤ G.dist (tip i) (tip j) at hh
  unfold cost
  omega

private def parity (b : Bool) : ℕ := if b then 1 else 0

lemma walk_parity {A : Type} {G : SimpleGraph A} {side : A → Bool}
    (flip : ∀ x y, G.Adj x y → side x ≠ side y) {x y : A} (w : G.Walk x y) :
    w.length % 2 = (parity (side x) + parity (side y)) % 2 := by
  induction w with
  | @nil x =>
    cases hx : side x <;> simp [parity, hx]
  | @cons x z y e w ih =>
    have neq := flip _ _ e
    simp only [SimpleGraph.Walk.length_cons]
    cases hx : side x <;> cases hz : side z <;> cases hy : side y <;>
      simp_all [parity] <;> omega

lemma lift_height {n p : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    {side : Fin n → Bool} (flip : ∀ x y, G.Adj x y → side x ≠ side y)
    {tip : Pin p → Fin n} (pinSide : ∀ i, side (tip i) = false) {h : Pin p → ℤ}
    (hw : ∀ i j, gap h i j ≤ metric G tip i j) :
    ∃ H : Fin n → ℤ, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ ∀ i, H (tip i) = 6*h i := by
  let f (x : Fin n) (i : Pin p) : ℤ := 6*h i + G.dist (tip i) x
  let pts (x : Fin n) := Finset.univ.image (f x)
  have ne (x) : (pts x).Nonempty := ⟨f x 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let H (x) := (pts x).min' (ne x)
  have lower (x) (i) : H x ≤ f x i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have attain (x) : ∃ i, f x i = H x := by
    have hm : H x ∈ pts x := Finset.min'_mem _ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  have edgeUpper (x y) (adj : G.Adj x y) : H x ≤ H y + 1 := by
    obtain ⟨i, hi⟩ := attain y
    have tri := hc.dist_triangle (u := tip i) (v := y) (w := x)
    have one : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr adj.symm
    rw [one] at tri
    rw [← hi]
    have hx := lower x i
    dsimp [f] at hx ⊢
    omega
  have Hpar (x) : H x % 2 = parity (side x) := by
    obtain ⟨i, hi⟩ := attain x
    obtain ⟨w, wl⟩ := hc.exists_walk_length_eq_dist (tip i) x
    have hp := walk_parity flip w
    rw [wl, pinSide] at hp
    cases hside : side x <;> simp [parity, hside] at hp ⊢
    all_goals rw [← hi]; dsimp [f]; omega
  refine ⟨H, ?_, ?_⟩
  · intro x y adj
    have hxy := edgeUpper x y adj
    have hyx := edgeUpper y x adj.symm
    have hneq : H x ≠ H y := by
      intro eq
      have hp := (Hpar x).symm.trans ((congrArg (fun k : ℤ => k % 2) eq).trans (Hpar y))
      have hs := flip _ _ adj
      cases hx : side x <;> cases hy : side y <;> simp_all [parity]
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    omega
  · intro i
    obtain ⟨j, hj⟩ := attain (tip i)
    have ha := lower (tip i) i
    simp [f] at ha
    refine le_antisymm ha ?_
    have bound := (hw j i).trans (metric_le_cost G tip j i)
    have hm : 6 * gap h j i ≤ G.dist (tip j) (tip i) := by
      unfold cost at bound
      omega
    have ha : h i - h j ≤ (gap h j i : ℤ) := by unfold gap; omega
    rw [← hj]
    dsimp [f]
    omega

end
end Wall

namespace Wall

open Classical

noncomputable section

structure Schedule (b : ℕ) (X : Type) (State : Fin (b+1) → Type) where
  par : Fin (b+1) → Fin (b+1)
  earlier : ∀ i, 0 < i.val → par i < i
  localOK : (i : Fin (b+1)) → State i → X → Prop
  matchParent : (i : Fin (b+1)) → State (par i) → State i → Prop

namespace Schedule

variable {b : ℕ} {X : Type} {State : Fin (b+1) → Type}
variable (T : Schedule b X State)

def Children (i : Fin (b+1)) := { j : Fin (b+1) // 0 < j.val ∧ T.par j = i }

lemma child_later {i : Fin (b+1)} (j : T.Children i) : i.val < j.val.val := by
  have h := T.earlier j.val j.property.1
  simpa [j.property.2] using h

def agrees {i : Fin (b+1)} (j : T.Children i) (x : State i) (y : State j.val) : Prop :=
  T.matchParent j.val (cast (congrArg State j.property.2.symm) x) y

lemma agrees_assignment {i : Fin (b+1)} (j : T.Children i) (a : (k : Fin (b+1)) → State k) :
    T.agrees j (a i) (a j.val) ↔ T.matchParent j.val (a (T.par j.val)) (a j.val) := by
  rcases j with ⟨j, pos, rfl⟩
  rfl

def Up (T : Schedule b X State) (x : X) (i : Fin (b+1)) (a : State i) : Prop :=
  T.localOK i a x ∧ ∀ j : T.Children i, ∃ y : State j.val, T.agrees j a y ∧ Up T x j.val y
termination_by b - i.val
decreasing_by
  have := T.child_later j
  have := j.val.isLt
  omega

lemma up_iff (x : X) (i : Fin (b+1)) (a : State i) :
    T.Up x i a ↔ T.localOK i a x ∧ ∀ j : T.Children i, ∃ y : State j.val, T.agrees j a y ∧ T.Up x j.val y := by
  rw [Up]

def Down (T : Schedule b X State) (x : X) (i : Fin (b+1)) (a : State i) : Prop :=
  T.Up x i a ∧ if h : 0 < i.val then ∃ y : State (T.par i), Down T x (T.par i) y ∧ T.matchParent i y a else True
termination_by i.val
decreasing_by exact T.earlier i h

lemma down_iff (x : X) (i : Fin (b+1)) (a : State i) :
    T.Down x i a ↔ T.Up x i a ∧
      if 0 < i.val then ∃ y : State (T.par i), T.Down x (T.par i) y ∧ T.matchParent i y a else True := by
  rw [Down]
  split <;> rfl

def Valid (x : X) (a : (i : Fin (b+1)) → State i) : Prop :=
  (∀ i, T.localOK i (a i) x) ∧ (∀ i, 0 < i.val → T.matchParent i (a (T.par i)) (a i))

def Ready (x : X) (k : ℕ) (a : (i : Fin (b+1)) → State i) : Prop :=
  ∀ i, i.val < k → T.Up x i (a i) ∧ (0 < i.val → T.matchParent i (a (T.par i)) (a i))

lemma valid_up (x : X) (a : (i : Fin (b+1)) → State i) (ha : T.Valid x a) (i : Fin (b+1)) :
    T.Up x i (a i) := by
  induction d : b - i.val using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    apply (T.up_iff x i (a i)).2
    refine ⟨ha.1 i, fun j => ⟨a j.val, (T.agrees_assignment j a).2 (ha.2 j.val j.property.1), ?_⟩⟩
    have hi := T.child_later j
    have hj := j.val.isLt
    exact ih _ (by omega) _ rfl

lemma valid_down (x : X) (a : (i : Fin (b+1)) → State i) (ha : T.Valid x a) (i : Fin (b+1)) :
    T.Down x i (a i) := by
  induction d : i.val using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    apply (T.down_iff x i (a i)).2
    refine ⟨T.valid_up x a ha i, ?_⟩
    by_cases hi : 0 < i.val
    · rw [if_pos hi]
      exact ⟨a (T.par i), ih _ (by simpa [← d] using T.earlier i hi) _ rfl, ha.2 i hi⟩
    · simp [hi]

lemma ready_valid (x : X) (a : (i : Fin (b+1)) → State i) (ha : T.Ready x (b+1) a) : T.Valid x a :=
  ⟨fun i => ((T.up_iff x i (a i)).1 (ha i i.isLt).1).1, fun i => (ha i i.isLt).2⟩

lemma prefix_install {x : X} {k : ℕ} {a : (i : Fin (b+1)) → State i} (ha : T.Ready x k a)
    (i : Fin (b+1)) (rank : i.val = k) (v : State i) (up : T.Up x i v)
    (compatible : 0 < i.val → T.matchParent i (a (T.par i)) v) :
    T.Ready x (k+1) (Function.update a i v) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
    refine ⟨up, fun hp => ?_⟩
    rw [Function.update_of_ne (ne_of_lt (T.earlier i hp))]
    exact compatible hp
  · have hne : j.val ≠ k := by intro h; exact eq (Fin.ext (h.trans rank.symm))
    have hlt : j.val < k := by omega
    rw [Function.update_of_ne eq]
    refine ⟨(ha j hlt).1, fun hp => ?_⟩
    have prior : T.par j < j := T.earlier j hp
    have neq : T.par j ≠ i := by intro h; rw [h] at prior; exact (not_lt_of_ge (Nat.le_of_lt hlt)) (rank ▸ prior)
    rw [Function.update_of_ne neq]
    exact (ha j hlt).2 hp

lemma extend_prefix {x : X} (k : ℕ) (a : (i : Fin (b+1)) → State i) (positive : 0 < k) (ready : T.Ready x k a) :
    ∃ f, T.Valid x f ∧ ∀ i, i.val < k → f i = a i := by
  induction d : b+1-k using Nat.strong_induction_on generalizing k a with
  | ind d ih =>
    by_cases hk : k < b+1
    · let i : Fin (b+1) := ⟨k,hk⟩
      have ipos : 0 < i.val := positive
      have prior : (T.par i).val < k := T.earlier i ipos
      let ch : T.Children (T.par i) := ⟨i,ipos,rfl⟩
      obtain ⟨v, compat, up⟩ := ((T.up_iff x (T.par i) (a (T.par i))).1 (ready (T.par i) prior).1).2 ch
      have compatible : T.matchParent i (a (T.par i)) v := compat
      let next := Function.update a i v
      have readyNext : T.Ready x (k+1) next := T.prefix_install ready i rfl v up (fun _ => compatible)
      obtain ⟨f,hvalid,hkeep⟩ := ih (b+1-(k+1)) (by omega) (k+1) next (by omega) readyNext rfl
      refine ⟨f,hvalid,fun j hj => (hkeep j (by omega)).trans ?_⟩
      have neq : j ≠ i := by intro eq; subst j; exact (Nat.lt_irrefl k) hj
      exact Function.update_of_ne neq _ _
    · exact ⟨a,T.ready_valid x a (fun i hi => ready i (by omega)),fun _ _ => rfl⟩

lemma root_exists (default : (i : Fin (b+1)) → State i) (x : X) :
    (∃ v : State 0, T.Up x 0 v) ↔ ∃ a, T.Valid x a := by
  constructor
  · rintro ⟨v,up⟩
    let a := Function.update default 0 v
    have start : T.Ready x 1 a := T.prefix_install (k:=0) (by simp [Ready]) 0 rfl v up (by simp)
    obtain ⟨f,good,_⟩ := T.extend_prefix 1 a (by decide) start
    exact ⟨f,good⟩
  · rintro ⟨a,ha⟩
    exact ⟨a 0,T.valid_up x a ha 0⟩

lemma down_exists (default : (i : Fin (b+1)) → State i) (x : X) (i : Fin (b+1)) (v : State i) :
    T.Down x i v ↔ ∃ a, T.Valid x a ∧ a i = v := by
  constructor
  · induction d : i.val using Nat.strong_induction_on generalizing i with
    | ind d ih =>
      intro hv
      obtain ⟨up,down⟩ := (T.down_iff x i v).1 hv
      have hprefix : ∃ a, T.Ready x i.val a ∧ (0 < i.val → T.matchParent i (a (T.par i)) v) := by
        by_cases hpos : 0 < i.val
        · rw [if_pos hpos] at down
          obtain ⟨u,ud,comp⟩ := down
          have hparent : (T.par i).val < i.val := T.earlier i hpos
          obtain ⟨a,ha,atParent⟩ := ih _ (by omega) _ u rfl ud
          refine ⟨a, fun j _ => ⟨T.valid_up x a ha j, ha.2 j⟩, fun _ => ?_⟩
          rw [atParent]
          exact comp
        · exact ⟨default, fun _ hj => False.elim (hpos (by omega)),fun hp => False.elim (hpos hp)⟩
      obtain ⟨a,ready,comp⟩ := hprefix
      let next := Function.update a i v
      have start : T.Ready x (i.val+1) next := T.prefix_install ready i rfl v up comp
      obtain ⟨f,hf,keep⟩ := T.extend_prefix (i.val+1) next (by omega) start
      exact ⟨f,hf,(keep i (by omega)).trans (Function.update_self _ _ _)⟩
  · rintro ⟨a,ha,rfl⟩
    exact T.valid_down x a ha i

end Schedule
end
end Wall

namespace Wall

open Classical
open scoped BigOperators

noncomputable section

structure Bags (p b : ℕ) where
  s : Pin b → ℕ
  atPin : (i : Pin b) → Fin (s i) → Pin p
  back : (i : Pin b) → Fin (s i) → Fin (s i)
  par : Pin b → Pin b
  pinInj : ∀ i, Function.Injective (atPin i)
  backEarlier : ∀ i j, 0 < j.val → (back i j).val < j.val
  parEarlier : ∀ i, 0 < i.val → par i < i
  running : ∀ i a, 0 < i.val → (∃ j, atPin i j = a) →
    (∃ k, k < i ∧ ∃ j, atPin k j = a) → ∃ j, atPin (par i) j = a
  hasAll : ∀ a, ∃ i j, atPin i j = a

namespace Bags

variable {p b : ℕ} (B : Bags p b)

def Mem (i : Pin b) (a : Pin p) : Prop := ∃ j, B.atPin i j = a

def loc {i a} (h : B.Mem i a) : Fin (B.s i) := Classical.choose h

@[simp] lemma at_loc {i a} (h : B.Mem i a) : B.atPin i (B.loc h) = a := Classical.choose_spec h

@[simp] lemma loc_at (i : Pin b) (j : Fin (B.s i)) : B.loc (show B.Mem i (B.atPin i j) from ⟨j,rfl⟩) = j :=
  B.pinInj i (B.at_loc ⟨j,rfl⟩)

def occurrences (a : Pin p) : Finset (Pin b) := Finset.univ.filter (fun i => B.Mem i a)

lemma occurrence_nonempty (a : Pin p) : (B.occurrences a).Nonempty := by
  obtain ⟨i,j,h⟩ := B.hasAll a
  exact ⟨i, by simp only [occurrences, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨j,h⟩⟩

def first (a : Pin p) : Pin b := (B.occurrences a).min' (B.occurrence_nonempty a)

lemma first_mem (a : Pin p) : B.Mem (B.first a) a := by
  have hm : B.first a ∈ B.occurrences a := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2

lemma first_le {i a} (h : B.Mem i a) : B.first a ≤ i :=
  Finset.min'_le _ _ (by simpa [occurrences] using h)

variable (D : Pin p → Pin p → ℕ) (diam : ℕ)

def stepBound (i : Pin b) (j : Fin (B.s i)) : ℕ := D (B.atPin i j) (B.atPin i (B.back i j))

def width (i : Pin b) (j : Fin (B.s i)) : ℕ :=
  if j.val = 0 then 1 else 2*(B.stepBound D i j)+1

def volume : ℕ := ∑ i : Pin b, ∏ j : Fin (B.s i), B.width D i j

structure Label (i : Pin b) where
  value : Fin (B.s i) → ℤ
  rootBound : ∀ j, j.val = 0 → (value j).natAbs ≤ diam
  stepBound : ∀ j, 0 < j.val → (value j - value (B.back i j)).natAbs ≤ B.stepBound D i j

lemma label_ext {i : Pin b} {x y : B.Label D diam i} (h : x.value = y.value) : x = y := by
  cases x
  cases y
  cases h
  rfl

def zeroLabel (i : Pin b) : B.Label D diam i := ⟨fun _ => 0, by simp, by simp⟩

private def inBand (w : ℕ) (z : ℤ) (hz : z.natAbs ≤ w) : Fin (2*w+1) :=
  ⟨(z + (w : ℤ)).toNat, by omega⟩

private lemma band_num (w : ℕ) (z : ℤ) (hz : z.natAbs ≤ w) :
    ((inBand w z hz).val : ℤ) = z + (w : ℤ) := by
  dsimp [inBand]
  omega

def anchorCode {i} (h : B.Label D diam i) : Fin (2*diam+1) :=
  if hs : 0 < B.s i then inBand diam (h.value ⟨0,hs⟩) (h.rootBound ⟨0,hs⟩ rfl)
  else ⟨0, by omega⟩

def jumpCode {i} (h : B.Label D diam i) (j : Fin (B.s i)) : Fin (B.width D i j) :=
  if z : j.val = 0 then ⟨0, by simp [width,z]⟩
  else ⟨(inBand (B.stepBound D i j) (h.value j-h.value (B.back i j)) (h.stepBound j (by omega))).val,
    by simp only [width, if_neg z]; exact Fin.isLt _⟩

def labelCode (i : Pin b) (h : B.Label D diam i) : Fin (2*diam+1) × ((j : Fin (B.s i)) → Fin (B.width D i j)) :=
  (B.anchorCode D diam h, B.jumpCode D diam h)

lemma labelCode_injective (i : Pin b) : Function.Injective (B.labelCode D diam i) := by
  intro x y eq
  apply label_ext
  funext j
  induction k : j.val using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    by_cases z : j.val = 0
    · have hs : 0 < B.s i := by have := j.isLt; omega
      have a := congrArg Prod.fst eq
      have same := congrArg (fun f : Fin (2*diam+1) => (f.val : ℤ)) a
      simp only [labelCode, anchorCode, dif_pos hs, band_num] at same
      have h0 : j = (⟨0,hs⟩ : Fin (B.s i)) := Fin.ext z
      rw [h0]
      omega
    · have hpos : 0 < j.val := by omega
      have hd := congrFun (congrArg Prod.snd eq) j
      have same := congrArg (fun f : Fin (B.width D i j) => (f.val : ℤ)) hd
      simp only [labelCode, jumpCode, dif_neg z, band_num] at same
      have prior : (B.back i j).val < j.val := B.backEarlier i j hpos
      have done := ih _ (by omega) (B.back i j) rfl
      omega

instance labelFintype (i : Pin b) : Fintype (B.Label D diam i) :=
  Fintype.ofInjective (B.labelCode D diam i) (B.labelCode_injective D diam i)

lemma label_card (i : Pin b) : Fintype.card (B.Label D diam i) ≤ (2*diam+1) * ∏ j : Fin (B.s i), B.width D i j := by
  convert Fintype.card_le_of_injective _ (B.labelCode_injective D diam i) using 1
  simp [Fintype.card_pi]

lemma states_le_volume : (∑ i, Fintype.card (B.Label D diam i)) ≤ (2*diam+1) * B.volume D := by
  rw [volume, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => B.label_card D diam i

def height {i a} (h : B.Label D diam i) (mem : B.Mem i a) : ℤ := h.value (B.loc mem)

def shared {i j : Pin b} (h : B.Label D diam i) (a : Pin p) : Option ℤ :=
  if mem : B.Mem i a ∧ B.Mem j a then some (B.height D diam h mem.1) else none

def compatible (i : Pin b) (up : B.Label D diam (B.par i)) (here : B.Label D diam i) : Prop :=
  (B.shared D diam (j := i) up : Pin p → Option ℤ) = (B.shared D diam (j := B.par i) here : Pin p → Option ℤ)

lemma compatible_at {i} {up : B.Label D diam (B.par i)} {here : B.Label D diam i}
    (ok : B.compatible D diam i up here) {a} (pu : B.Mem (B.par i) a) (ph : B.Mem i a) :
    B.height D diam up pu = B.height D diam here ph := by
  have h := congrFun ok a
  have hp : B.Mem (B.par i) a ∧ B.Mem i a := ⟨pu,ph⟩
  have hc : B.Mem i a ∧ B.Mem (B.par i) a := ⟨ph,pu⟩
  simpa only [shared, dif_pos hp, dif_pos hc, Option.some.injEq] using h

def joined (labels : (i : Pin b) → B.Label D diam i) (a : Pin p) : ℤ :=
  B.height D diam (labels (B.first a)) (B.first_mem a)

lemma joined_at (labels : (i : Pin b) → B.Label D diam i)
    (matchAll : ∀ i, 0 < i.val → B.compatible D diam i (labels (B.par i)) (labels i))
    (i : Pin b) (a : Pin p) (mem : B.Mem i a) : B.joined D diam labels a = B.height D diam (labels i) mem := by
  induction k : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases eq : B.first a = i
    · subst i; rfl
    · have earlier := lt_of_le_of_ne (B.first_le mem) eq
      have he : (B.first a).val < i.val := earlier
      have positive : 0 < i.val := by omega
      have prior : (B.par i).val < i.val := B.parEarlier i positive
      have parentMem : B.Mem (B.par i) a := B.running i a positive mem ⟨B.first a,earlier,B.first_mem a⟩
      exact (ih _ (by omega) (B.par i) parentMem rfl).trans (B.compatible_at D diam (matchAll i positive) parentMem mem)

end Bags
end
end Wall

namespace Wall
namespace PulseList
open CircuitLowerBounds
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

end PulseList

namespace FiniteGateBank

open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PulseList (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    PulseList.eval_and2,PulseList.eval_or2, readI,readJ] <;> rfl

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

end FiniteGateBank
end Wall

namespace Wall.Bank

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_61177.Wall.FiniteGateBank
open Classical
open scoped BigOperators

noncomputable section

variable {X J Y : Type} {n : ℕ} {raw : X → List Bool}

def decideAs (f : X → Prop) : X → Bool := fun x => decide (f x)

def Keeps (p q : Net n) : Prop := ∀ f, p.has raw f → q.has raw f

lemma input (p : Net n) (width : ∀ x, (raw x).length = n) (i : ℕ) (hi : i < n) :
    p.has raw (fun x => (raw x).getD i false) :=
  ⟨i,by omega,fun x => PulseList.getD_run p.gates (raw x) i (by rw [width]; exact hi)⟩

lemma transfer {p : Net n} {f g : X → Bool} (haveF : p.has raw f) (same : ∀ x, f x = g x) :
    p.has raw g := by
  obtain ⟨i,hi,hr⟩ := haveF
  exact ⟨i,hi,fun x => (hr x).trans (same x)⟩

lemma transferTrue {p : Net n} {f g : X → Bool} (haveF : p.has raw f)
    (same : ∀ x, f x = true ↔ g x = true) : p.has raw g := by
  apply transfer haveF
  intro x
  exact Bool.eq_iff_iff.mpr (same x)

lemma allList (width : ∀ x, (raw x).length = n) (p : Net n)
    (one : p.has raw (fun _ => true)) (l : List J) (f : J → X → Bool)
    (known : ∀ a ∈ l, p.has raw (f a)) :
    ∃ r, Grow raw p r l.length 0 ∧ r.has raw (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,one⟩
  | cons j l ih =>
    obtain ⟨q,gq,tail⟩ := ih (fun v hv => known v (by simp [hv]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) tail true
    exact ⟨r,chain gq gr,by simpa [List.all_cons] using ans⟩

lemma buildMany (p : Net n) (S : Finset J) (cost : J → ℕ) (request : J → (X → Bool) → Prop)
    (build : ∀ j ∈ S, ∀ q : Net n, Keeps (raw:=raw) p q →
      ∃ r, Grow raw q r (cost j) 0 ∧ ∀ f, request j f → r.has raw f) :
    ∃ r, Grow raw p r (∑ j ∈ S, cost j) 0 ∧ ∀ j ∈ S, ∀ f, request j f → r.has raw f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,by simpa using start raw p,by simp⟩
  | @insert j S before ih =>
    obtain ⟨q,gq,old⟩ := ih (fun k hk => build k (Finset.mem_insert_of_mem hk))
    obtain ⟨r,gr,new⟩ := build j (Finset.mem_insert_self _ _) q gq.1
    refine ⟨r,?_,?_⟩
    · rw [Finset.sum_insert before, Nat.add_comm]
      simpa using chain gq gr
    · intro k hk f hf
      rcases Finset.mem_insert.mp hk with eq | hm
      · subst k; exact new f hf
      · exact gr.1 f (old k hm f hf)

lemma buildEach (p : Net n) (S : Finset J) (cost : J → ℕ) (f : J → X → Bool)
    (build : ∀ j ∈ S, ∀ q : Net n, Keeps (raw:=raw) p q →
      ∃ r, Grow raw q r (cost j) 0 ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (∑ j ∈ S,cost j) 0 ∧ ∀ j ∈ S, r.has raw (f j) := by
  obtain ⟨r,gr,h⟩ := buildMany (raw:=raw) p S cost (fun j g => g = f j) (by
    intro j hj q hg
    obtain ⟨z,gz,out⟩ := build j hj q hg
    exact ⟨z,gz,by rintro _ rfl; exact out⟩)
  exact ⟨r,gr,fun j hj => h j hj _ rfl⟩

def orFiber [Fintype J] (key : J → Y) (f : J → X → Bool) (k : Y) : X → Bool :=
  decideAs (fun x => ∃ j, key j = k ∧ f j x = true)

lemma fibers (width : ∀ x, (raw x).length = n) [Fintype J] (p : Net n)
    (zero : p.has raw (fun _ => false)) (key : J → Y) (f : J → X → Bool)
    (haveInput : ∀ j, p.has raw (f j)) :
    ∃ r, Grow raw p r (Fintype.card J) 0 ∧ ∀ k, r.has raw (orFiber key f k) := by
  classical
  let keys := Finset.univ.image key
  let fiber (k : Y) : Finset J := Finset.univ.filter (fun j => key j = k)
  have size : (∑ k ∈ keys, (fiber k).card) = Fintype.card J := by
    simpa [keys,fiber] using (Finset.card_eq_sum_card_image key (Finset.univ : Finset J)).symm
  obtain ⟨r,gr,outs⟩ := buildEach p keys (fun k => (fiber k).card) (orFiber key f) (by
    intro k _ q hq
    let l := (fiber k).toList
    obtain ⟨r,gr,ans⟩ := anyList width q (hq _ zero) l f (fun j _ => hq _ (haveInput j))
    refine ⟨r,?_,transferTrue ans ?_⟩
    · simpa [l] using gr
    · intro x
      simp [l, fiber, orFiber, decideAs, List.any_eq_true, and_assoc])
  refine ⟨r,size ▸ gr,fun k => ?_⟩
  by_cases hk : k ∈ keys
  · exact outs k hk
  · refine transfer (gr.1 _ zero) (fun x => ?_)
    have hn : ¬∃ j, key j = k ∧ f j x = true := by
      rintro ⟨j,rfl,_⟩
      exact hk (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp [orFiber, decideAs, hn]

lemma monotoneOfZero (p : Net n) (h : p.cost = 0) (o : ℕ) : Monotone2 ⟨p.gates,o⟩ := by
  intro g hg
  unfold Net.cost NotBracket.notCount at h
  have hs := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h)
  have hnot : g.op ≠ GateOp.not := by
    intro he
    have hn := hs g hg
    simpa [he] using hn
  obtain ⟨ho,hl⟩ := p.fan g hg
  change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at ho
  exact ⟨ho.elim Or.inl (fun hh => hh.elim Or.inr (fun hn => (hnot hn).elim)),hl⟩

end
end Wall.Bank

namespace Wall.Bank

open PEqualNP.Outside.L_meta_61177.Wall.FiniteGateBank
open Classical
open scoped BigOperators

noncomputable section

variable {X : Type} {n : ℕ} {raw : X → List Bool}

lemma ordered (p : Net n) {m : ℕ} (cost : Fin m → ℕ) (need : Fin m → (X → Bool) → Prop)
    (step : ∀ (i : Fin m) (q : Net n), Keeps (raw:=raw) p q →
      (∀ j : Fin m, j < i → ∀ f, need j f → q.has raw f) →
      ∃ r, Grow raw q r (cost i) 0 ∧ ∀ f, need i f → r.has raw f) :
    ∃ r, Grow raw p r (∑ i, cost i) 0 ∧ ∀ i f, need i f → r.has raw f := by
  let first (k : ℕ) : Finset (Fin m) := Finset.univ.filter (fun i => i.val < k)
  have builtPrefix (k : ℕ) (hk : k ≤ m) : ∃ q, Grow raw p q (∑ i ∈ first k, cost i) 0 ∧
      ∀ i : Fin m, i.val < k → ∀ f, need i f → q.has raw f := by
    induction k with
    | zero => exact ⟨p,by simpa [first] using start raw p,by simp⟩
    | succ k ih =>
      have kl : k < m := by omega
      let i : Fin m := ⟨k,kl⟩
      obtain ⟨q,gq,hq⟩ := ih (by omega)
      obtain ⟨r,gr,hr⟩ := step i q gq.1 (fun j hj => hq j hj)
      have update : first (k+1) = insert i (first k) := by
        ext j
        simp only [first,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro hj
          by_cases eq : j.val = k
          · exact Or.inl (Fin.ext eq)
          · exact Or.inr (by omega)
        · rintro (rfl | h) <;> have e := i.isLt <;> dsimp [i] at * <;> omega
      have fresh : i ∉ first k := by simp [first,i]
      refine ⟨r,?_ ,?_⟩
      · rw [update, Finset.sum_insert fresh, Nat.add_comm]
        simpa using chain gq gr
      · intro j hj f hf
        have jm : j ∈ first (k+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
        rw [update, Finset.mem_insert] at jm
        rcases jm with rfl | hm
        · exact hr f hf
        · exact gr.1 _ (hq _ ((Finset.mem_filter.mp hm).2) f hf)
  obtain ⟨r,gr,haveAll⟩ := builtPrefix m le_rfl
  have allIndexes : first m = Finset.univ := by ext i; simp [first,i.isLt]
  exact ⟨r,by simpa [allIndexes] using gr,fun i => haveAll i i.isLt⟩

end
end Wall.Bank

namespace Wall

open Classical
open scoped BigOperators

noncomputable section

abbrev Menu (q K : ℕ) := Fin q → Fin (2*K+1) → Bool

def optionOK {q K : ℕ} (menu : Menu q K) (e : Fin q) (delta : ℤ) : Prop :=
  ∃ j : Fin (2*K+1), delta = (j.val : ℤ)-K ∧ menu e j = true

def fits {p q K : ℕ} (D : Pin p → Pin p → ℕ) (u v : Fin q → Pin p) (menu : Menu q K) (h : Pin p → ℤ) : Prop :=
  (∀ i j, gap h i j ≤ D i j) ∧ ∀ e, optionOK menu e (h (v e)-h (u e))

def goodHeight {n p q K : ℕ} (G : SimpleGraph (Fin n)) (tip : Pin p → Fin n)
    (u v : Fin q → Pin p) (menu : Menu q K) (h : Pin p → ℤ) : Prop :=
  ∃ (H : Fin n → ℤ) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    (∀ x, H x % 3 = ((f x).val : ℤ)) ∧
    (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ a, H (tip a) = 6*h a) ∧
    ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ optionOK menu e (h (v e)-h (u e))

theorem good_iff_fits {n p q K : ℕ} {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n}
    (hc : G.Connected) {side : Fin n → Bool} (flip : ∀ x y, G.Adj x y → side x ≠ side y)
    (pins : ∀ i, side (tip i) = false) (u v : Fin q → Pin p) (menu : Menu q K) (h : Pin p → ℤ) :
    goodHeight G tip u v menu h ↔ fits (metric G tip) u v menu h := by
  constructor
  · rintro ⟨H,f,mid,_,adj,heightAt,menus⟩
    exact ⟨le_metric_of_cost (pin_cost_of_height hc adj heightAt),fun e => (menus e).2.2⟩
  · rintro ⟨metricOK,menus⟩
    obtain ⟨H,edge,heightAt⟩ := lift_height hc flip pins metricOK
    let f (x : Fin n) : Fin 3 := ⟨(H x % 3).toNat, by
      have h := Int.emod_lt_of_pos (H x) (by decide : (0 : ℤ) < 3)
      omega⟩
    have residue (x) : H x % 3 = ((f x).val : ℤ) := by
      have h := Int.emod_nonneg (H x) (by decide : (3 : ℤ) ≠ 0)
      dsimp [f]
      omega
    have pinZero (i : Pin p) : f (tip i) = 0 := by
      apply Fin.ext
      have eq := residue (tip i)
      rw [heightAt i] at eq
      change (6*h i) % 3 = ((f (tip i)).val : ℤ) at eq
      change (f (tip i)).val = 0
      omega
    refine ⟨H,f,fun _ => 1,residue,edge,heightAt,fun e => ⟨?_,?_,menus e⟩⟩
    · rw [pinZero]; change (1 : Fin 3) ≠ 0; decide
    · rw [pinZero]; change (1 : Fin 3) ≠ 0; decide

lemma fits_shift {p q K : ℕ} {D : Pin p → Pin p → ℕ} {u v : Fin q → Pin p} {menu : Menu q K}
    {h : Pin p → ℤ} (ok : fits D u v menu h) (c : ℤ) : fits D u v menu (fun a => h a-c) := by
  refine ⟨?_,?_⟩
  · intro i j
    simpa [gap, sub_sub_sub_cancel_right] using ok.1 i j
  · intro e
    simpa [sub_sub_sub_cancel_right] using ok.2 e

def diameter {p : ℕ} (D : Pin p → Pin p → ℕ) : ℕ := Finset.univ.sup (fun a => Finset.univ.sup (D a))

lemma diameter_ge {p : ℕ} (D : Pin p → Pin p → ℕ) (a c : Pin p) : D a c ≤ diameter D := by
  exact (Finset.le_sup (f := D a) (Finset.mem_univ c)).trans
    (Finset.le_sup (f := fun x => Finset.univ.sup (D x)) (Finset.mem_univ a))

def RowSet {p : ℕ} (D : Pin p → Pin p → ℕ) : Finset (Pin p → ℕ) := Finset.univ.image D

abbrev Row {p : ℕ} (D : Pin p → Pin p → ℕ) := { f // f ∈ RowSet D }

def rowOf {p : ℕ} (D : Pin p → Pin p → ℕ) (i : Pin p) : Row D :=
  ⟨D i, Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩⟩

def rep {p : ℕ} (D : Pin p → Pin p → ℕ) (r : Row D) : Pin p :=
  Classical.choose (Finset.mem_image.mp r.property)

lemma rep_row {p : ℕ} (D : Pin p → Pin p → ℕ) (r : Row D) : D (rep D r) = r.val :=
  (Classical.choose_spec (Finset.mem_image.mp r.property)).2

lemma rep_height {p : ℕ} (D : Pin p → Pin p → ℕ) (diag : ∀ a, D a a = 0) (h : Pin p → ℤ)
    (bound : ∀ a c, gap h a c ≤ D a c) (a : Pin p) : h (rep D (rowOf D a)) = h a := by
  apply gap_eq_zero
  have hh := bound (rep D (rowOf D a)) a
  rw [show D (rep D (rowOf D a)) a = D a a from congrFun (rep_row D (rowOf D a)) a, diag] at hh
  exact Nat.eq_zero_of_le_zero hh

namespace Bags

variable {p b q K : ℕ} (B : Bags p b) (D : Pin p → Pin p → ℕ) (diam : ℕ)
variable (E : SimpleGraph (Pin p)) (u v : Fin q → Pin p)

def Static (source : Pin p) (i : Pin b) (label : B.Label D diam i) : Prop :=
  (∀ a c (ma : B.Mem i a) (mc : B.Mem i c), E.Adj a c →
    (B.height D diam label mc - B.height D diam label ma).natAbs ≤ D a c) ∧
  (∀ m : B.Mem i source, B.height D diam label m = 0)

def query (i : Pin b) (label : B.Label D diam i) (e : Fin q) (menu : Menu q K) : Bool :=
  if mem : B.Mem i (u e) ∧ B.Mem i (v e) then
    let δ := B.height D diam label mem.2 - B.height D diam label mem.1
    if hj : ∃ j : Fin (2*K+1), δ = (j.val : ℤ)-K then menu e (Classical.choose hj) else false
  else true

lemma query_iff (i : Pin b) (label : B.Label D diam i) (e : Fin q) (menu : Menu q K) :
    B.query D diam u v i label e menu = true ↔
    ∀ (mu : B.Mem i (u e)) (mv : B.Mem i (v e)),
      optionOK menu e (B.height D diam label mv - B.height D diam label mu) := by
  by_cases h : B.Mem i (u e) ∧ B.Mem i (v e)
  · let δ := B.height D diam label h.2 - B.height D diam label h.1
    unfold query
    rw [dif_pos h]
    change (if hj : ∃ j : Fin (2*K+1), δ = (j.val : ℤ)-K then menu e (Classical.choose hj) else false) = true ↔ _
    by_cases hJ : ∃ j : Fin (2*K+1), δ = (j.val : ℤ)-K
    · rw [dif_pos hJ]
      constructor
      · intro yes mu mv
        exact ⟨Classical.choose hJ,Classical.choose_spec hJ,yes⟩
      · intro yes
        obtain ⟨j,eq,on⟩ := yes h.1 h.2
        have code := Classical.choose_spec hJ
        have hval : j.val = (Classical.choose hJ).val := by change δ = (j.val : ℤ)-K at eq; omega
        rw [← Fin.ext hval]
        exact on
    · rw [dif_neg hJ]
      constructor
      · simp
      · intro yes
        obtain ⟨j,equal,_⟩ := yes h.1 h.2
        exact (hJ ⟨j,equal⟩).elim
  · rw [query, dif_neg h]
    simp only [true_implies, true_iff]
    exact fun mu mv => (h ⟨mu,mv⟩).elim

def schedule (source : Pin p) : Schedule b (Menu q K) (B.Label D diam) where
  par := B.par
  earlier := B.parEarlier
  localOK := fun i lab menu => B.Static D diam E source i lab ∧ ∀ e, B.query D diam u v i lab e menu = true
  matchParent := B.compatible D diam

lemma states_from_fits {source : Pin p} {menu : Menu q K} {h : Pin p → ℤ}
    (hd : ∀ a c, D a c ≤ diam) (withSource : h source = 0) (ok : fits D u v menu h) :
    ∃ f, (B.schedule D diam E u v source).Valid menu f ∧ B.joined D diam f = h := by
  let f (i : Pin b) : B.Label D diam i := ⟨fun j => h (B.atPin i j),
    fun j _ => by
      have bound := (ok.1 source (B.atPin i j)).trans (hd source (B.atPin i j))
      simpa [gap,withSource] using bound,
    fun j _ => by
      have bound := ok.1 (B.atPin i j) (B.atPin i (B.back i j))
      rw [gap_comm] at bound
      exact bound⟩
  have value (i : Pin b) (a : Pin p) (m : B.Mem i a) : B.height D diam (f i) m = h a := by
    simp [height,f]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    change B.Static D diam E source i (f i) ∧ ∀ e, B.query D diam u v i (f i) e menu = true
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a c ma mc _
      rw [value i c mc, value i a ma]
      exact ok.1 a c
    · intro m
      rw [value i source m,withSource]
    · intro e
      apply (B.query_iff D diam u v i (f i) e menu).2
      intro mu mv
      rw [value i (v e) mv,value i (u e) mu]
      exact ok.2 e
  · intro i _
    change B.compatible D diam i (f (B.par i)) (f i)
    funext a
    by_cases both : B.Mem (B.par i) a ∧ B.Mem i a
    · have other : B.Mem i a ∧ B.Mem (B.par i) a := ⟨both.2,both.1⟩
      simp only [shared,dif_pos both,dif_pos other,value]
    · have other : ¬ (B.Mem i a ∧ B.Mem (B.par i) a) := fun h => both ⟨h.2,h.1⟩
      simp only [shared,dif_neg both,dif_neg other]
  · funext a
    exact value (B.first a) a (B.first_mem a)

lemma fits_from_states {n : ℕ} {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n}
    (hc : G.Connected) (hD : D = metric G tip) (hclose : ∀ a c, close G tip E a c = D a c)
    (edgeHome : ∀ a c, E.Adj a c → ∃ i, B.Mem i a ∧ B.Mem i c)
    (menuHome : ∀ e, ∃ i, B.Mem i (u e) ∧ B.Mem i (v e))
    {source : Pin p} {menu : Menu q K} {f : (i : Pin b) → B.Label D diam i}
    (ok : (B.schedule D diam E u v source).Valid menu f) :
    fits D u v menu (B.joined D diam f) ∧ B.joined D diam f source = 0 := by
  have co (i) (a) (m : B.Mem i a) := B.joined_at D diam f ok.2 i a m
  have hd : ∀ a c, E.Adj a c → gap (B.joined D diam f) a c ≤ D a c := by
    intro a c adj
    obtain ⟨i, ma, mc⟩ := edgeHome a c adj
    have ok' : B.Static D diam E source i (f i) := (ok.1 i).1
    unfold gap
    rw [co i a ma, co i c mc]
    exact ok'.1 a c ma mc adj
  have allDist : ∀ a c, gap (B.joined D diam f) a c ≤ D a c := by
    subst D
    exact metric_of_edges hc hclose hd
  refine ⟨⟨allDist,?_⟩,?_⟩
  · intro e
    obtain ⟨i,mu,mv⟩ := menuHome e
    rw [co i (v e) mv,co i (u e) mu]
    exact (B.query_iff D diam u v i (f i) e menu).1 ((ok.1 i).2 e) mu mv
  · exact (ok.1 (B.first source)).1.2 (B.first_mem source)

end Bags
end
end Wall

namespace Wall

open FiniteGateBank Classical

noncomputable section

variable {q K : ℕ}

def inputCount (q K : ℕ) := q*(2*K+1)+2

def flatFn (menu : Menu q K) (i : Fin (q*(2*K+1))) : Bool :=
  let a := finProdFinEquiv.symm i
  menu a.1 a.2

def inputFn (menu : Menu q K) : Fin (inputCount q K) → Bool :=
  Fin.append (flatFn menu) (![false,true] : Fin 2 → Bool)

def bits (menu : Menu q K) : List Bool :=
  (List.ofFn (fun e => List.ofFn (menu e))).flatten ++ [false,true]

lemma flatten_eq (menu : Menu q K) : List.ofFn (flatFn menu) = (List.ofFn (fun e => List.ofFn (menu e))).flatten := by
  rw [List.ofFn_mul (m := q) (n := 2*K+1)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext e
  apply congrArg List.ofFn
  funext j
  have he : (⟨e.val*(2*K+1)+j.val,by
      calc
        e.val*(2*K+1)+j.val < e.val*(2*K+1)+(2*K+1) := Nat.add_lt_add_left j.isLt _
        _ = (e.val+1)*(2*K+1) := (Nat.succ_mul _ _).symm
        _ ≤ q*(2*K+1) := Nat.mul_le_mul_right _ e.isLt⟩ : Fin (q*(2*K+1))) =
        finProdFinEquiv (e,j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  dsimp [flatFn]
  rw [he]
  simp

lemma bits_eq (menu : Menu q K) : bits menu = List.ofFn (inputFn menu) := by
  change bits menu = List.ofFn (Fin.append (flatFn menu) (![false,true] : Fin 2 → Bool))
  rw [List.ofFn_fin_append,flatten_eq]
  rfl

lemma bits_length (menu : Menu q K) : (bits menu).length = inputCount q K := by simp [bits_eq]

lemma input_eq (menu : Menu q K) (i : Fin (inputCount q K)) : (bits menu).getD i.val false = inputFn menu i := by
  rw [bits_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp [i.isLt]),List.getElem_ofFn]
  rfl

lemma rawAvailable (p : Net (inputCount q K)) (i : Fin (inputCount q K)) :
    p.has bits (fun m : Menu q K => inputFn m i) :=
  Bank.transfer (Bank.input p bits_length i.val i.isLt) (fun m => input_eq m i)

lemma menuAvailable (p : Net (inputCount q K)) (e : Fin q) (j : Fin (2*K+1)) :
    p.has bits (fun m : Menu q K => m e j) := by
  apply Bank.transfer (rawAvailable p (Fin.castAdd 2 (finProdFinEquiv (e,j))))
  intro m
  simp [inputFn,flatFn]

lemma falseAvailable (p : Net (inputCount q K)) : p.has bits (fun _ : Menu q K => false) := by
  apply Bank.transfer (rawAvailable p (Fin.natAdd (q*(2*K+1)) (0 : Fin 2)))
  intro m
  simp [inputFn]

lemma trueAvailable (p : Net (inputCount q K)) : p.has bits (fun _ : Menu q K => true) := by
  apply Bank.transfer (rawAvailable p (Fin.natAdd (q*(2*K+1)) (1 : Fin 2)))
  intro m
  simp [inputFn]

end
end Wall

namespace Wall

open FiniteGateBank Classical
open scoped BigOperators

noncomputable section

variable {b n : ℕ} {X : Type} {State : Pin b → Type} [∀ i, Fintype (State i)]

structure Keys (T : Schedule b X State) (Key : Type) where
  parentKey : (i : Pin b) → State (T.par i) → Key
  childKey : (i : Pin b) → State i → Key
  correctness : ∀ i x y, T.matchParent i x y ↔ parentKey i x = childKey i y

namespace Pass

variable {T : Schedule b X State} {Key : Type} (K : Keys T Key)
variable {raw : X → List Bool}

abbrev stateCount := ∑ i : Pin b, Fintype.card (State i)

def localBit (T : Schedule b X State) (i : Pin b) (a : State i) : X → Bool :=
  Bank.decideAs (T.localOK i a)

def upBit (T : Schedule b X State) (i : Pin b) (a : State i) : X → Bool :=
  Bank.decideAs (fun x => T.Up x i a)

def downBit (T : Schedule b X State) (i : Pin b) (a : State i) : X → Bool :=
  Bank.decideAs (fun x => T.Down x i a)

lemma count_ge (i : Pin b) : Fintype.card (State i) ≤ stateCount (State:=State) :=
  Finset.single_le_sum (f := fun j : Pin b => Fintype.card (State j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma atIndex (T : Schedule b X State) {i j : Pin b} (eq : i = j) (a : State j) :
    ∃ v : State i, upBit T j a = upBit T i v := by
  subst i
  exact ⟨a,rfl⟩

include K

private lemma upStep (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (one : p.has raw (fun _ => true)) (i : Pin b)
    (own : ∀ a, p.has raw (localBit T i a)) (later : ∀ j, i < j → ∀ a, p.has raw (upBit T j a)) :
    ∃ r, Grow raw p r (stateCount (State:=State) + (b+2)*Fintype.card (State i)) 0 ∧
      ∀ a, r.has raw (upBit T i a) := by
  let child (j : Pin b) : Prop := 0 < j.val ∧ T.par j = i
  let need (j : Pin b) (f : X → Bool) : Prop := child j ∧ ∃ k, f = Bank.orFiber (K.childKey j) (upBit T j) k
  obtain ⟨middle,mg,messages⟩ := Bank.buildMany p (Finset.univ : Finset (Pin b))
    (fun j => Fintype.card (State j)) need (by
      intro j _ q old
      by_cases h : child j
      · have hl : i < j := T.child_later (⟨j,h⟩ : T.Children i)
        obtain ⟨r,gr,out⟩ := Bank.fibers width q (old _ zero) (K.childKey j) (upBit T j)
          (fun a => old _ (later j hl a))
        refine ⟨r,gr,?_⟩
        rintro f ⟨_,k,rfl⟩
        exact out k
      · exact ⟨q,allowance (start raw q) (Nat.zero_le _),fun _ hf => (h hf.1).elim⟩)
  obtain ⟨ending,eg,outputs⟩ := Bank.buildEach middle (Finset.univ : Finset (State i))
    (fun _ => b+2) (upBit T i) (by
      intro a _ q old
      let f (j : Pin b) : X → Bool :=
        if h : child j then Bank.orFiber (K.childKey j) (upBit T j)
          (K.parentKey j (cast (congrArg State h.2.symm) a)) else fun _ => true
      have hasMsg (j : Pin b) : q.has raw (f j) := by
        by_cases h : child j
        · rw [show f j = Bank.orFiber (K.childKey j) (upBit T j)
              (K.parentKey j (cast (congrArg State h.2.symm) a)) by simp [f,h]]
          exact old _ (messages j (Finset.mem_univ _) _ ⟨h,_,rfl⟩)
        · simpa [f,h] using old _ (mg.1 _ one)
      let order := (Finset.univ : Finset (Pin b)).toList
      obtain ⟨r,g1,all⟩ := Bank.allList width q (old _ (mg.1 _ one)) order f (fun j _ => hasMsg j)
      obtain ⟨z,g2,both⟩ := binary width r _ _ (g1.1 _ (old _ (mg.1 _ (own a)))) all true
      refine ⟨z,?_,Bank.transferTrue both ?_⟩
      · simpa [order,Nat.add_assoc] using chain g1 g2
      · intro x
        simp only [if_true, Bool.and_eq_true, localBit, upBit, Bank.decideAs, decide_eq_true_eq,
          List.all_eq_true,order,Finset.mem_toList,Finset.mem_univ,true_implies]
        rw [T.up_iff x i a]
        refine ⟨fun ⟨hlocal,hmsg⟩ => ⟨hlocal,?_⟩,fun ⟨hlocal,hmsg⟩ => ⟨hlocal,?_⟩⟩
        · intro j
          have h := hmsg j.val
          simp only [f, dif_pos (show child j.val from j.property), Bank.orFiber, Bank.decideAs,
            decide_eq_true_eq,upBit] at h
          obtain ⟨y,key,up⟩ := h
          exact ⟨y,(K.correctness _ _ _).2 key.symm,up⟩
        · intro j
          by_cases h : child j
          · simp only [f,dif_pos h,Bank.orFiber,Bank.decideAs,decide_eq_true_eq,upBit]
            obtain ⟨y,comp,up⟩ := hmsg ⟨j,h⟩
            exact ⟨y,((K.correctness _ _ _).1 comp).symm,up⟩
          · simp [f,h])
  refine ⟨ending,?_,fun a => outputs a (Finset.mem_univ _)⟩
  simpa [stateCount,Finset.sum_const,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm] using chain mg eg

lemma buildUp (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (one : p.has raw (fun _ => true))
    (localWires : ∀ i a, p.has raw (localBit T i a)) :
    ∃ r, Grow raw p r ((2*b+3)*stateCount (State:=State)) 0 ∧ ∀ i a, r.has raw (upBit T i a) := by
  let S := stateCount (State:=State)
  let cost (i : Pin b) := S + (b+2)*Fintype.card (State i.rev)
  let need (i : Pin b) (f : X → Bool) : Prop := ∃ a : State i.rev, f = upBit T i.rev a
  obtain ⟨r,gr,ans⟩ := Bank.ordered p cost need (by
    intro i q keep ready
    obtain ⟨z,gz,outs⟩ := upStep K width q (keep _ zero) (keep _ one) i.rev
      (fun a => keep _ (localWires i.rev a)) (by
        intro j hj a
        have prior : j.rev < i := by
          change j.rev.val < i.val
          have hj' : i.rev.val < j.val := hj
          simp only [Fin.val_rev] at hj' ⊢
          have hi := i.isLt; have hl := j.isLt
          omega
        apply ready j.rev prior
        exact atIndex T (Fin.rev_rev j) a)
    exact ⟨z,gz,by rintro _ ⟨a,rfl⟩; exact outs a⟩)
  have reordered : (∑ i : Pin b, Fintype.card (State i.rev)) = S := by
    let rev : Pin b ≃ Pin b := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
    exact Equiv.sum_comp rev (fun i : Pin b => Fintype.card (State i))
  have total : (∑ i, cost i) = (2*b+3)*S := by
    dsimp only [cost]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, reordered]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    ring
  refine ⟨r,total ▸ gr,fun i a => ans i.rev _ ?_⟩
  exact atIndex T (Fin.rev_rev i) a

lemma buildDown (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (upWires : ∀ i a, p.has raw (upBit T i a)) :
    ∃ r, Grow raw p r ((b+2)*stateCount (State:=State)) 0 ∧ ∀ i a, r.has raw (downBit T i a) := by
  let S := stateCount (State:=State)
  let cost (i : Pin b) := S + Fintype.card (State i)
  let need (i : Pin b) (f : X → Bool) : Prop := ∃ a : State i, f = downBit T i a
  obtain ⟨r,gr,ans⟩ := Bank.ordered p cost need (by
    intro i q old ready
    by_cases pos : 0 < i.val
    · have prior := T.earlier i pos
      obtain ⟨z,gz,parents⟩ := Bank.fibers width q (old _ zero) (K.parentKey i) (downBit T (T.par i))
        (fun a => ready (T.par i) prior _ ⟨a,rfl⟩)
      obtain ⟨w,gw,outs⟩ := Bank.buildEach z (Finset.univ : Finset (State i)) (fun _ => 1) (downBit T i) (by
        intro a _ y keep
        obtain ⟨v,gv,both⟩ := binary width y _ _ (keep _ (gz.1 _ (old _ (upWires i a))))
          (keep _ (parents (K.childKey i a))) true
        refine ⟨v,gv,Bank.transferTrue both (fun x => ?_)⟩
        simp only [if_true,Bool.and_eq_true,upBit,downBit,Bank.orFiber,Bank.decideAs,decide_eq_true_eq,
          ]
        rw [T.down_iff x i a,if_pos pos]
        refine ⟨fun ⟨u,y,ky,dy⟩ => ⟨u,y,dy,(K.correctness _ _ _).2 ky⟩,
          fun ⟨u,y,dy,comp⟩ => ⟨u,y,(K.correctness _ _ _).1 comp,dy⟩⟩)
      have cg : Grow raw q w (Fintype.card (State (T.par i)) + Fintype.card (State i)) 0 := by
        simpa using chain gz gw
      refine ⟨w,allowance cg (Nat.add_le_add_right (count_ge (T.par i)) _),?_⟩
      rintro f ⟨a,rfl⟩
      exact outs a (Finset.mem_univ _)
    · refine ⟨q,allowance (start raw q) (Nat.zero_le _),?_⟩
      rintro f ⟨a,rfl⟩
      exact Bank.transferTrue (old _ (upWires i a)) (by
        intro x
        simp only [upBit,downBit,Bank.decideAs,decide_eq_true_eq]
        rw [T.down_iff x i a,if_neg pos,and_true]))
  have total : (∑ i, cost i) = (b+2)*S := by
    dsimp only [cost]
    rw [Finset.sum_add_distrib]
    change (∑ _ : Pin b, S) + S = _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    ring
  exact ⟨r,total ▸ gr,fun i a => ans i _ ⟨a,rfl⟩⟩

end Pass
end
end Wall

namespace Wall

open FiniteGateBank Classical
open scoped BigOperators

noncomputable section

namespace Bags

variable {p b q K : ℕ} (B : Bags p b) (D : Pin p → Pin p → ℕ) (diam : ℕ)
variable (E : SimpleGraph (Pin p)) (u v : Fin q → Pin p)

abbrev StateCount := Pass.stateCount (State:=B.Label D diam)

def keys (source : Pin p) : Keys (B.schedule (K:=K) D diam E u v source) (Pin p → Option ℤ) where
  parentKey := fun i a => B.shared D diam (j:=i) a
  childKey := fun i a => B.shared D diam (j:=B.par i) a
  correctness := fun _ _ _ => Iff.rfl

lemma queryAvailable (pnet : Net (inputCount q K)) (i : Pin b) (lab : B.Label D diam i) (e : Fin q) :
    pnet.has (bits (q:=q) (K:=K)) (B.query D diam u v i lab e) := by
  by_cases both : B.Mem i (u e) ∧ B.Mem i (v e)
  · let d := B.height D diam lab both.2 - B.height D diam lab both.1
    by_cases code : ∃ j : Fin (2*K+1), d = (j.val : ℤ)-K
    · refine Bank.transfer (menuAvailable pnet e (Classical.choose code)) (fun m => ?_)
      simp [query,both,d,code]
    · refine Bank.transfer (falseAvailable pnet) (fun m => ?_)
      simp [query,both,d,code]
  · exact Bank.transfer (trueAvailable pnet) (fun m => by simp [query,both])

lemma buildLocal (source : Pin p) (net : Net (inputCount q K)) :
    ∃ r, Grow (bits (q:=q) (K:=K)) net r (q*B.StateCount D diam) 0 ∧
      ∀ i a, r.has bits (Pass.localBit (B.schedule (K:=K) D diam E u v source) i a) := by
  let T := B.schedule (K:=K) D diam E u v source
  let indexes := (Finset.univ : Finset ((i : Pin b) × B.Label D diam i))
  obtain ⟨r,gr,out⟩ := Bank.buildEach net indexes (fun _ => q) (fun a => Pass.localBit T a.1 a.2) (by
    intro pair _ work _
    obtain ⟨i,a⟩ := pair
    by_cases h : B.Static D diam E source i a
    · let l := (Finset.univ : Finset (Fin q)).toList
      obtain ⟨z,gz,ans⟩ := Bank.allList bits_length work (trueAvailable work) l (B.query D diam u v i a)
        (fun e _ => B.queryAvailable D diam u v work i a e)
      refine ⟨z,by simpa [l] using gz,Bank.transferTrue ans ?_⟩
      intro m
      simp [Pass.localBit,T,schedule,Bank.decideAs,h,l,List.all_eq_true]
    · refine ⟨work,allowance (start bits work) (Nat.zero_le _),Bank.transfer (falseAvailable work) ?_⟩
      intro m
      simp [Pass.localBit,T,schedule,Bank.decideAs,h])
  refine ⟨r,?_,fun i a => out ⟨i,a⟩ (Finset.mem_univ _)⟩
  simpa [indexes,Finset.sum_const,Nat.nsmul_eq_mul,Fintype.card_sigma,StateCount,Nat.mul_comm] using gr

def mainBit (source : Pin p) : Menu q K → Bool :=
  Bank.decideAs (fun menu => ∃ a : B.Label D diam 0, (B.schedule D diam E u v source).Up menu 0 a)

def outBit (source : Pin p) (r : Row D) (w : ℤ) : Menu q K → Bool :=
  let target := rep D r
  Bank.orFiber (fun label : B.Label D diam (B.first target) => B.height D diam label (B.first_mem target))
    (Pass.downBit (B.schedule D diam E u v source) (B.first target)) w

lemma buildSource (source : Pin p) (net : Net (inputCount q K)) :
    ∃ r, Grow (bits (q:=q) (K:=K)) net r ((q+8*b+Fintype.card (Row D)+10)*B.StateCount D diam) 0 ∧
      r.has (bits (q:=q) (K:=K)) (B.mainBit (K:=K) D diam E u v source) ∧ ∀ c w, r.has (bits (q:=q) (K:=K)) (B.outBit D diam E u v source c w) := by
  let T := B.schedule (K:=K) D diam E u v source
  let S := B.StateCount D diam
  let cls := Fintype.card (Row D)
  obtain ⟨l,gl,localWires⟩ := B.buildLocal D diam E u v source net
  obtain ⟨up,gu,upWires⟩ := Pass.buildUp (B.keys D diam E u v source) bits_length l (falseAvailable l)
    (trueAvailable l) localWires
  obtain ⟨down,gd,downWires⟩ := Pass.buildDown (B.keys D diam E u v source) bits_length up (falseAvailable up) upWires
  let roots := (Finset.univ : Finset (B.Label D diam 0)).toList
  obtain ⟨m,gm,rootBit⟩ := anyList bits_length down (falseAvailable down) roots (Pass.upBit T 0)
    (fun a _ => gd.1 _ (upWires 0 a))
  have rootWire : m.has (bits (q:=q) (K:=K)) (B.mainBit D diam E u v source) := by
    apply Bank.transferTrue rootBit
    intro menu
    simp [roots,mainBit,T,Pass.upBit,Bank.decideAs,List.any_eq_true]
  have gm' : Grow (bits (q:=q) (K:=K)) down m S 0 := allowance gm (by
    simpa [roots,S,StateCount] using (Pass.count_ge (State:=B.Label D diam) (0 : Pin b)))
  let need (c : Row D) (f : Menu q K → Bool) := ∃ w, f = B.outBit D diam E u v source c w
  obtain ⟨r,gr,out⟩ := Bank.buildMany m (Finset.univ : Finset (Row D)) (fun _ => S) need (by
    intro c _ work old
    let target := rep D c
    let i := B.first target
    obtain ⟨z,gz,ans⟩ := Bank.fibers bits_length work (falseAvailable work)
      (fun a : B.Label D diam i => B.height D diam a (B.first_mem target)) (Pass.downBit T i)
      (fun a => old _ (gm.1 _ (downWires i a)))
    refine ⟨z,allowance gz (Pass.count_ge (State:=B.Label D diam) i),?_⟩
    rintro f ⟨w,rfl⟩
    exact ans w)
  have gr' : Grow (bits (q:=q) (K:=K)) m r (cls*S) 0 := by simpa [cls,Finset.sum_const,Nat.nsmul_eq_mul] using gr
  have chainAll := chain (chain (chain (chain gl gu) gd) gm') gr'
  have cap : q*S + (2*b+3)*S + (b+2)*S + S + cls*S ≤ (q+8*b+cls+10)*S := by
    have he : q*S + (2*b+3)*S + (b+2)*S + S + cls*S = (q+3*b+cls+6)*S := by ring
    rw [he]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨r,allowance chainAll cap,gr.1 _ rootWire,fun c w => out c (Finset.mem_univ _) _ ⟨w,rfl⟩⟩

end Bags
end
end Wall

namespace Wall

open FiniteGateBank Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

noncomputable section

section Correctness

variable {n p b q K : ℕ} (B : Bags p b) (D : Pin p → Pin p → ℕ) (diam : ℕ)
variable {G : SimpleGraph (Fin n)} {tip : Pin p → Fin n} (hc : G.Connected)
variable (hD : D = metric G tip) (hd : ∀ a c, D a c ≤ diam)
variable (E : SimpleGraph (Pin p)) (u v : Fin q → Pin p)
variable (closure : ∀ a c, close G tip E a c = D a c)
variable (edgeHome : ∀ a c, E.Adj a c → ∃ i, B.Mem i a ∧ B.Mem i c)
variable (menuHome : ∀ e, ∃ i, B.Mem i (u e) ∧ B.Mem i (v e))

include hc hD hd closure edgeHome menuHome

lemma main_correct (source : Pin p) (m : Menu q K) :
    B.mainBit D diam E u v source m = true ↔ ∃ h, fits D u v m h ∧ h source = 0 := by
  simp only [Bags.mainBit,Bank.decideAs,decide_eq_true_eq]
  rw [(B.schedule D diam E u v source).root_exists (B.zeroLabel D diam)]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨B.joined D diam f,B.fits_from_states D diam E u v hc hD closure edgeHome menuHome hf⟩
  · rintro ⟨h,hf,atSource⟩
    obtain ⟨f,hv,_⟩ := B.states_from_fits D diam E u v hd atSource hf
    exact ⟨f,hv⟩

lemma outlet_correct (source : Pin p) (r : Row D) (w : ℤ) (m : Menu q K) :
    B.outBit D diam E u v source r w m = true ↔ ∃ h, fits D u v m h ∧ h source = 0 ∧ h (rep D r) = w := by
  let dest := rep D r
  let i := B.first dest
  let T := B.schedule (K:=K) D diam E u v source
  simp only [Bags.outBit,Bank.orFiber,Bank.decideAs,decide_eq_true_eq,Pass.downBit]
  change (∃ a : B.Label D diam i, B.height D diam a (B.first_mem dest) = w ∧ T.Down m i a) ↔ _
  constructor
  · rintro ⟨a,atDest,down⟩
    obtain ⟨f,valid,atBag⟩ := (T.down_exists (B.zeroLabel D diam) m i a).1 down
    obtain ⟨ok,zero⟩ := B.fits_from_states D diam E u v hc hD closure edgeHome menuHome valid
    refine ⟨B.joined D diam f,ok,zero,?_⟩
    change B.height D diam (f i) (B.first_mem dest) = w
    rw [atBag,atDest]
  · rintro ⟨h,ok,zero,atDest⟩
    obtain ⟨f,valid,unfolded⟩ := B.states_from_fits D diam E u v hd zero ok
    refine ⟨f i,?_,(T.down_exists (B.zeroLabel D diam) m i (f i)).2 ⟨f,valid,rfl⟩⟩
    change B.joined D diam f dest = w
    rw [unfolded,atDest]

lemma out_difference (diag : ∀ a, D a a = 0) (a c : Pin p) (w : ℤ) (m : Menu q K) :
    B.outBit D diam E u v (rep D (rowOf D a)) (rowOf D c) w m = true ↔
      ∃ h, fits D u v m h ∧ h c-h a = w := by
  rw [outlet_correct B D diam hc hD hd E u v closure edgeHome menuHome]
  constructor
  · rintro ⟨h,hf,zero,gap⟩
    refine ⟨h,hf,?_⟩
    have ha := rep_height D diag h hf.1 a
    have hc := rep_height D diag h hf.1 c
    omega
  · rintro ⟨h,hf,hgap⟩
    let sh := h (rep D (rowOf D a))
    have ha := rep_height D diag h hf.1 a
    have hc := rep_height D diag h hf.1 c
    refine ⟨fun i => h i-sh,fits_shift hf sh,by simp [sh],?_⟩
    change h (rep D (rowOf D c))-sh = w
    dsimp [sh]
    omega

end Correctness

theorem buildWall {n p q K b : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (tip : Pin p → Fin n) (hc : G.Connected) (flip : ∀ x y, G.Adj x y → side x ≠ side y)
    (pins : ∀ i, side (tip i) = false) (E : SimpleGraph (Pin p)) (B : Bags p b) (u v : Fin q → Pin p)
    (closure : ∀ i j, close G tip E i j = metric G tip i j)
    (edgeHome : ∀ a c, E.Adj a c → ∃ i, B.Mem i a ∧ B.Mem i c)
    (menuHome : ∀ e, ∃ i, B.Mem i (u e) ∧ B.Mem i (v e)) :
    let D := metric G tip
    let d := diameter D
    let classes := (RowSet D).card
    ∃ (C : Circuit) (out : Pin p → Pin p → Fin (2*n+1) → ℕ),
      Monotone2 C ∧ NestedCover.ReadsBack (inputCount q K) C ∧
      C.size ≤ classes*(q+8*b+classes+10)*(2*d+1)*B.volume D ∧
      C.output < inputCount q K + C.size ∧ (∀ a c w, out a c w < inputCount q K + C.size) ∧
      ∀ m : Menu q K,
        ((C.wires (bits m)).getD C.output false = true ↔ ∃ h, goodHeight G tip u v m h) ∧
        (∀ a c w, (C.wires (bits m)).getD (out a c w) false = true ↔
          ∃ h, goodHeight G tip u v m h ∧ h c-h a = (w.val : ℤ)-n) := by
  dsimp only
  let D := metric G tip
  let diam := diameter D
  let classes := Fintype.card (Row D)
  let cap := (q+8*b+classes+10)*B.StateCount D diam
  let need (a : Row D) (f : Menu q K → Bool) : Prop :=
    f = B.mainBit D diam E u v (rep D a) ∨ ∃ (c : Row D) (w : ℤ), f = B.outBit D diam E u v (rep D a) c w
  let start := empty (inputCount q K)
  obtain ⟨net,grow,available⟩ := Bank.buildMany (raw:=(bits (q:=q) (K:=K))) start
    (Finset.univ : Finset (Row D)) (fun _ => cap) need (by
    intro a _ work _
    obtain ⟨r,gr,hmain,other⟩ := B.buildSource D diam E u v (rep D a) work
    refine ⟨r,gr,?_⟩
    rintro f (rfl | ⟨c,w,rfl⟩)
    · exact hmain
    · exact other c w)
  let a₀ := rowOf D (0 : Pin p)
  have mainProvided : net.has (bits (q:=q) (K:=K)) (B.mainBit D diam E u v (rep D a₀)) :=
    available a₀ (Finset.mem_univ _) _ (Or.inl rfl)
  have outsProvided (a c : Pin p) (w : Fin (2*n+1)) :
      net.has (bits (q:=q) (K:=K)) (B.outBit D diam E u v (rep D (rowOf D a)) (rowOf D c) ((w.val : ℤ)-n)) :=
    available (rowOf D a) (Finset.mem_univ _) _ (Or.inr ⟨_,_,rfl⟩)
  let C : Circuit := ⟨net.gates,Classical.choose mainProvided⟩
  let outputs (a c : Pin p) (w : Fin (2*n+1)) := Classical.choose (outsProvided a c w)
  have zero : net.cost = 0 := by simpa [start,FiniteGateBank.empty,Net.cost,NotBracket.notCount] using grow.2.2
  have bound : net.gates.length ≤ classes*cap := by
    simpa [start,FiniteGateBank.empty,classes,Finset.sum_const,Nat.nsmul_eq_mul] using grow.2.1
  have states := B.states_le_volume D diam
  have cEq : classes = (RowSet D).card := Fintype.card_coe _
  have combined : C.size ≤ (RowSet D).card*(q+8*b+(RowSet D).card+10)*(2*diam+1)*B.volume D := by
    calc
      C.size ≤ classes * cap := bound
      _ = classes*(q+8*b+classes+10)*B.StateCount D diam := by dsimp [cap]; ring
      _ ≤ classes*(q+8*b+classes+10)*((2*diam+1)*B.volume D) := Nat.mul_le_mul_left _ states
      _ = _ := by rw [cEq]; ring
  refine ⟨C,outputs,Bank.monotoneOfZero net zero _,net.readsBack,combined,
    (Classical.choose_spec mainProvided).1,fun a c w => (Classical.choose_spec (outsProvided a c w)).1,?_⟩
  intro m
  have hg (h : Pin p → ℤ) : goodHeight G tip u v m h ↔ fits D u v m h := good_iff_fits hc flip pins u v m h
  constructor
  · change (PulseList.run net.gates (bits m)).getD (Classical.choose mainProvided) false = true ↔ _
    rw [(Classical.choose_spec mainProvided).2 m,main_correct B D diam hc rfl (diameter_ge D) E u v closure edgeHome menuHome]
    constructor
    · rintro ⟨h,ok,_⟩
      exact ⟨h,(hg h).2 ok⟩
    · rintro ⟨h,ok⟩
      exact ⟨fun i => h i-h (rep D a₀),fits_shift ((hg h).1 ok) _,sub_self _⟩
  · intro a c w
    change (PulseList.run net.gates (bits m)).getD (Classical.choose (outsProvided a c w)) false = true ↔ _
    rw [(Classical.choose_spec (outsProvided a c w)).2 m,
      out_difference B D diam hc rfl (diameter_ge D) E u v closure edgeHome menuHome (metric_self G tip)]
    exact exists_congr fun h => and_congr_left' (hg h).symm

end
end Wall

end PEqualNP.Outside.L_meta_61177

set_option maxHeartbeats 1800000 in
open PEqualNP.Outside.L_meta_61177.Wall in
theorem PEqualNP.Outside.L_meta_61177 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n p : Nat,
  let V := Fin n
  let P := Fin (p+1)
  ∀ (G : SimpleGraph V) (side : V → Bool) (tip : P → V),
    G.Connected → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let cost := fun i j : P => G.dist (tip i) (tip j) / 6
    let close := fun (E : SimpleGraph P) =>
      (List.finRange (p+1)).foldl
        (fun (D : P → P → Nat) k => fun i j => min (D i j) (D i k + D k j))
        (fun i j => if i = j then 0 else if E.Adj i j then cost i j else n+1)
    let D := close ⊤
    let classes := (Finset.univ.image (fun a : P => D a)).card
    let diam := Finset.univ.sup (fun a : P => Finset.univ.sup (fun c : P => D a c))
    ∀ E : SimpleGraph P, (∀ i j, close E i j = D i j) →
      ∀ q K b : Nat, ∀ (u v : Fin q → P) (s : Fin (b+1) → Nat)
        (atPin : (i : Fin (b+1)) → Fin (s i) → P)
        (back : (i : Fin (b+1)) → Fin (s i) → Fin (s i))
        (par : Fin (b+1) → Fin (b+1)),
        let mem := fun (i : Fin (b+1)) (a : P) => ∃ j, atPin i j = a
        (∀ i, Function.Injective (atPin i)) →
        (∀ i j, 0 < j.val → (back i j).val < j.val) →
        (∀ i, 0 < i.val → par i < i) →
        (∀ i a, 0 < i.val → mem i a → (∃ k, k < i ∧ mem k a) → mem (par i) a) →
        (∀ a, ∃ i, mem i a) →
        (∀ a c, E.Adj a c → ∃ i, mem i a ∧ mem i c) →
        (∀ e, ∃ i, mem i (u e) ∧ mem i (v e)) →
        let volume := ∑ i : Fin (b+1), ∏ j : Fin (s i),
          if j.val = 0 then 1 else 2*(D (atPin i j) (atPin i (back i j)))+1
        let inputs := q*(2*K+1)+2
        let J := Fin (2*K+1)
        let W := Fin (2*n+1)
        ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : P → P → W → Nat),
          PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
          C.size ≤ classes*(q+8*b+classes+10)*(2*diam+1)*volume ∧
          C.output < inputs+C.size ∧ (∀ a c w, out a c w < inputs+C.size) ∧
          ∀ menu : Fin q → J → Bool,
            let bits := (List.ofFn (fun e => List.ofFn (menu e))).flatten ++ [false,true]
            let good := fun h : P → Int => ∃ (H : V → Int) (f : V → Fin 3)
                (mid : Fin q → Fin 3),
              (∀ x, H x % 3 = ((f x).val : Int)) ∧
              (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
              (∀ a, H (tip a) = 6*h a) ∧
              (∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
                ∃ j : J, h (v e)-h (u e) = (j.val : Int)-K ∧ menu e j = true)
            ((C.wires bits).getD C.output false = true ↔ ∃ h, good h) ∧
            (∀ a c w, (C.wires bits).getD (out a c w) false = true ↔
              ∃ h, good h ∧ h c-h a = (w.val : Int)-n)) := by
  classical
  dsimp only
  intro n p G side tip hc flip pinSide E closure q K b u v s atPin back par
  intro injective earlierIndex earlierBag running covers edgeHome menuHome
  let B : Bags p b := ⟨s, atPin, back, par, injective, earlierIndex, earlierBag, running, covers⟩
  have agree (F : SimpleGraph (Pin p)) :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       (List.finRange (p+1)).foldl
         (fun D k i j => min (D i j) (D i k + D k j))
         (fun i j => if i = j then 0 else if F.Adj i j then G.dist (tip i) (tip j) / 6 else n+1)) =
        close G tip F := by
    dsimp only [close]
    apply congrArg (fun init : Pin p → Pin p → Nat => (List.finRange (p+1)).foldl relax init)
    funext i j
    by_cases eq : i = j
    · simp [eq]
    · by_cases edge : F.Adj i j <;> simp [eq,edge,cost]
  simp only [agree] at closure ⊢
  obtain ⟨C,out,mono,reads,budget,rootRange,outRange,semantics⟩ :=
    buildWall (K:=K) G side tip hc flip pinSide E B u v closure edgeHome menuHome
  have classesAgree :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       (Finset.univ.image (fun a : Pin p => close G tip ⊤ a)).card) = (RowSet (metric G tip)).card := by
    apply congrArg Finset.card
    ext f
    simp only [RowSet, Finset.mem_image]
  have volumeAgree :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       ∑ i : Pin b, ∏ j : Fin (s i),
        if j.val = 0 then 1 else 2*(close G tip ⊤ (atPin i j) (atPin i (back i j)))+1) =
       B.volume (metric G tip) := by
    unfold Bags.volume Bags.width Bags.stepBound
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases z : j.val = 0 <;> simp [z, B]
  refine ⟨C,out,mono,reads,?_,rootRange,outRange,?_⟩
  · simp only [classesAgree, volumeAgree]
    exact budget
  · simpa only [goodHeight, optionOK, bits] using semantics
