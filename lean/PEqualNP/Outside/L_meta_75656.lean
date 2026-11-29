import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75656

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stp x

def Good (g : Gate) : Prop := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = stp (W gs x) g := by simp [W]

theorem W_len (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_snoc, stp]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_len (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_big (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem mono (gs : List Gate) : (∀ g ∈ gs, Good g) → ∀ x y : List Bool, x.length = y.length →
    (∀ i, x.getD i false = true → y.getD i false = true) →
    ∀ i, (W gs x).getD i false = true → (W gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro _ x y _ h i hi; exact h i hi
  | append_singleton gs g ih =>
    intro hg x y hxy h i hi
    have IH := ih (fun g' h => hg g' (by simp [h])) x y hxy h
    have hgg : Good g := hg g (by simp)
    have hL : (W gs x).length = (W gs y).length := by rw [W_len, W_len, hxy]
    rw [W_snoc, stp] at hi ⊢
    rcases lt_trichotomy i (W gs x).length with h1 | h1 | h1
    · rw [getD_lt _ _ _ h1] at hi
      rw [getD_lt _ _ _ (hL ▸ h1)]
      exact IH i hi
    · rw [h1, getD_len] at hi
      rw [h1, hL, getD_len]
      rcases hgg.1 with ho | ho
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id] at hi ⊢
        exact fun j hj => IH j (hi j hj)
      · rw [ho] at hi ⊢
        simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id] at hi ⊢
        obtain ⟨j, hj, hj'⟩ := hi
        exact ⟨j, hj, IH j hj'⟩
    · rw [getD_big _ _ (by simp; omega)] at hi
      exact absurd hi (by simp)

def ro (v : Fin 5) : List Bool := List.replicate 5 false ++ List.ofFn (fun j : Fin 5 => decide (j = v))
def lo (u : Fin 5) : List Bool := List.ofFn (fun j : Fin 5 => decide (j = u)) ++ List.replicate 5 false

theorem agree1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ (u : ℕ) →
    (oneEach u v).getD i false = (ro v).getD i false := by decide +kernel
theorem agree2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, i ≠ 5 + (v : ℕ) →
    (oneEach u v).getD i false = (lo u).getD i false := by decide +kernel
theorem below1 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (ro v).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem below2 : ∀ (u : Fin 5) (v : Fin 5), ∀ i < 10, (lo u).getD i false = true →
    (oneEach u v).getD i false = true := by decide +kernel
theorem oe_len : ∀ (u : Fin 5) (v : Fin 5), (oneEach u v).length = 10 := by decide +kernel
theorem ro_len : ∀ v : Fin 5, (ro v).length = 10 := by decide +kernel
theorem lo_len : ∀ v : Fin 5, (lo v).length = 10 := by decide +kernel

theorem below_of (x y : List Bool) (hx : x.length = 10)
    (h : ∀ i < 10, x.getD i false = true → y.getD i false = true) :
    ∀ i, x.getD i false = true → y.getD i false = true := by
  intro i hi
  by_cases h8 : i < 10
  · exact h i h8 hi
  · rw [getD_big _ _ (by omega)] at hi; exact absurd hi (by simp)

theorem row_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (u : Fin 5)
    (hu : (u : ℕ) ∉ D) : ∀ u' v, A u v = true → A u' v = true := by
  intro u' v h
  rw [← hrep u v, hD (oneEach u v) (ro v) (oe_len u v) (ro_len v) (fun i hi =>
    agree1 u v i (by simpa using hD8 hi) (fun h => hu (h ▸ hi)))] at h
  rw [← hrep u' v]
  exact mono C.gates hC (ro v) (oneEach u' v) (by rw [ro_len, oe_len])
    (below_of _ _ (ro_len v) (below1 u' v)) C.output h

theorem col_in (C : Circuit) (hC : ∀ g ∈ C.gates, Good g) (A : Fin 5 → Fin 5 → Bool)
    (hrep : Represents A C) (D : Finset ℕ) (hD8 : D ⊆ Finset.range 10)
    (hD : ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y) (v : Fin 5)
    (hv : 5 + (v : ℕ) ∉ D) : ∀ v' u, A u v = true → A u v' = true := by
  intro v' u h
  rw [← hrep u v, hD (oneEach u v) (lo u) (oe_len u v) (lo_len u) (fun i hi =>
    agree2 u v i (by simpa using hD8 hi) (fun h => hv (h ▸ hi)))] at h
  rw [← hrep u v']
  exact mono C.gates hC (lo u) (oneEach u v') (by rw [lo_len, oe_len])
    (below_of _ _ (lo_len u) (below2 u v')) C.output h

lemma getD_other (l : List Bool) (b : Bool) (i : ℕ) (h : i ≠ l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  by_cases early : i < l.length
  · exact getD_lt l b i early
  · rw [getD_big _ _ (by simp; omega), getD_big _ _ (by omega)]

theorem support (gs : List Gate) (fit : ∀ g ∈ gs, Good g) (Q : Finset ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.range 10 ∧ D.card ≤ Q.card + gs.length ∧
      ∀ (x y : List Bool), x.length = 10 → y.length = 10 →
        (∀ i ∈ D, x.getD i false = y.getD i false) →
        ∀ w ∈ Q, (W gs x).getD w false = (W gs y).getD w false := by
  induction gs using List.reverseRecOn generalizing Q with
  | nil =>
      let D := Q.filter (· < 10)
      refine ⟨D, ?_, ?_, ?_⟩
      · intro i hi
        simpa only [Finset.mem_range] using (Finset.mem_filter.mp hi).2
      · simpa using Finset.card_le_card (Finset.filter_subset (s := Q) (· < 10))
      · intro x y lx ly agree i hi
        by_cases h : i < 10
        · exact agree i (Finset.mem_filter.mpr ⟨hi,h⟩)
        · change x.getD i false = y.getD i false
          rw [getD_big _ _ (by omega), getD_big _ _ (by omega)]
  | append_singleton gs g ih =>
      let k := 10 + gs.length
      let E := Q.erase k ∪ (if k ∈ Q then g.inputs.toFinset else ∅)
      have count : E.card ≤ Q.card + 1 := by
        dsimp only [E]
        split
        · rename_i present
          have ha := Finset.card_union_le (Q.erase k) g.inputs.toFinset
          have hb := Finset.card_erase_of_mem present
          have hc := List.toFinset_card_le g.inputs
          have hd := (fit g (by simp)).2
          have he := Finset.card_pos.mpr ⟨k, present⟩
          omega
        · simp only [Finset.union_empty]
          have := Finset.card_le_card (Finset.erase_subset k Q)
          omega
      obtain ⟨D, initial, size, det⟩ := ih (fun h hm => fit h (by simp [hm])) E
      refine ⟨D, initial, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro x y lx ly agree w hw
        have lenx : (W gs x).length = k := by simp [W_len, lx, k]
        have leny : (W gs y).length = k := by simp [W_len, ly, k]
        rw [W_snoc, W_snoc, stp, stp]
        by_cases h : w = k
        · rw [h, ← lenx, getD_len, lenx, ← leny, getD_len]
          congr 1
          apply List.map_congr_left
          intro i hi
          apply det x y lx ly agree i
          have present : k ∈ Q := h ▸ hw
          exact Finset.mem_union_right _ (by simp [present, hi])
        · rw [getD_other _ _ _ (by rwa [lenx]), getD_other _ _ _ (by rwa [leny])]
          exact det x y lx ly agree w (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨h, hw⟩))

def target (u v : Fin 5) : Bool := Nat.testBit 8521761 (5 * u.val + v.val)

def required : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8}

lemma rowNeeded : ∀ u : Fin 5, u.val ∈ required →
    ∃ u' v : Fin 5, target u v = true ∧ target u' v = false := by decide +kernel

lemma colNeeded : ∀ v : Fin 5, 5 + v.val ∈ required →
    ∃ v' u : Fin 5, target u v = true ∧ target u v' = false := by decide +kernel

lemma contradiction (C : Circuit) (legal : Monotone2 C) (short : C.size ≤ 7)
    (correct : Represents target C) : False := by
  have good : ∀ g ∈ C.gates, Good g := by
    intro g hg
    simpa [Good, Set.mem_insert_iff] using legal g hg
  obtain ⟨D, hD, size, det⟩ := support C.gates good {C.output}
  have detC : ∀ (x y : List Bool), x.length = 10 → y.length = 10 →
      (∀ i ∈ D, x.getD i false = y.getD i false) → C.eval x = C.eval y :=
    fun x y hx hy agree => det x y hx hy agree C.output (Finset.mem_singleton_self _)
  have under10 : ∀ i ∈ required, i < 10 := by decide +kernel
  have sub : required ⊆ D := by
    intro i hi
    by_contra absent
    have h10 := under10 i hi
    by_cases h5 : i < 5
    · obtain ⟨u', v, ht, hf⟩ := rowNeeded ⟨i,h5⟩ hi
      have conflict := row_in C good target correct D hD detC ⟨i,h5⟩ absent u' v ht
      rw [hf] at conflict
      cases conflict
    · have eq : 5 + (i - 5) = i := by omega
      obtain ⟨v', u, ht, hf⟩ := colNeeded ⟨i-5, by omega⟩ (by simpa only [eq] using hi)
      have conflict := col_in C good target correct D hD detC ⟨i-5, by omega⟩
        (by simpa only [eq] using absent) v' u ht
      rw [hf] at conflict
      cases conflict
  have enough := Finset.card_le_card sub
  have nine : required.card = 9 := by decide
  rw [nine] at enough
  simp only [Finset.card_singleton] at size
  change C.gates.length ≤ 7 at short
  omega

def parents (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def gain (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def expense (gs : List Gate) : ℕ := (gs.map gain).sum

def forward (g : Gate) (sg : Bool) : Bool :=
  match g.op with
  | .not => !sg
  | _ => sg

def ordered (sg a b : Bool) : Prop :=
  if sg then (a = true → b = true) else (b = true → a = true)

lemma ordered_refl (sg a : Bool) : ordered sg a a := by
  cases sg <;> simp [ordered]

lemma ordered_not (sg a b : Bool) (h : ordered (!sg) a b) :
    ordered sg (!a) (!b) := by
  cases sg <;> cases a <;> cases b <;> simp_all [ordered]

lemma parents_count (g : Gate) (fit : g.inputs.length ≤ 2) :
    (parents g).toFinset.card ≤ gain g + 1 := by
  have step := List.toFinset_card_le (parents g)
  rcases g with ⟨op,ins⟩
  have insFit : ins.length ≤ 2 := fit
  cases op <;> simp [parents,gain] at step ⊢ <;> omega

lemma gain_le_one (g : Gate) : gain g ≤ 1 := by
  rcases g with ⟨op,ins⟩
  cases op <;> simp [gain]

lemma expense_le (gs : List Gate) : expense gs ≤ gs.length := by
  induction gs with
  | nil => simp [expense]
  | cons g gs ih =>
    have h := gain_le_one g
    simp only [expense,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

lemma expense_lt_of_not (gs : List Gate) (ex : ∃ g ∈ gs, g.op = GateOp.not) :
    expense gs < gs.length := by
  obtain ⟨g,hg,ng⟩ := ex
  obtain ⟨lo,hi,rfl⟩ := List.append_of_mem hg
  have eq : gain g = 0 := by simp [gain,ng]
  have a := expense_le lo
  have b := expense_le hi
  simp [expense,eq] at a b ⊢
  omega

def outputValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval ((parents g).map (fun i => w.getD i false))

lemma actual_output (g : Gate) (w : List Bool) :
    g.op.eval (g.inputs.map (fun i => w.getD i false)) = outputValue g w := by
  rcases g with ⟨op,ins⟩
  cases op <;> try rfl
  cases ins <;> rfl

lemma and_mono (l : List ℕ) (a b : ℕ → Bool)
    (order : ∀ i ∈ l, a i = true → b i = true) :
    (l.map a).all id = true → (l.map b).all id = true := by
  intro main
  simp only [List.all_eq_true,List.mem_map,id_eq] at main ⊢
  rintro _ ⟨i,hi,rfl⟩
  exact order i hi (main _ ⟨i,hi,rfl⟩)

lemma or_mono (l : List ℕ) (a b : ℕ → Bool)
    (order : ∀ i ∈ l, a i = true → b i = true) :
    (l.map a).any id = true → (l.map b).any id = true := by
  intro main
  simp only [List.any_eq_true,List.mem_map,id_eq] at main ⊢
  obtain ⟨_,⟨i,hi,rfl⟩,hv⟩ := main
  exact ⟨b i,⟨i,hi,rfl⟩,order i hi hv⟩

lemma output_order (g : Gate) (hlegal : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (sg : Bool) (x y : List Bool)
    (h : ∀ i ∈ parents g, ordered (forward g sg) (x.getD i false) (y.getD i false)) :
    ordered sg (outputValue g x) (outputValue g y) := by
  rcases g with ⟨op,ins⟩
  rcases hlegal with rfl | rfl | rfl
  · cases sg
    · exact and_mono ins _ _ h
    · exact and_mono ins _ _ h
  · cases sg
    · exact or_mono ins _ _ h
    · exact or_mono ins _ _ h
  · cases ins with
    | nil => exact ordered_refl _ _
    | cons i xs =>
      have hh := h i (by simp [parents])
      change ordered (!sg) (x.getD i false) (y.getD i false) at hh
      change ordered sg (!(x.getD i false)) (!(y.getD i false))
      exact ordered_not sg _ _ hh

def tracks (gs : List Gate) (Q D : Finset ℕ) : Prop :=
  ∀ x y : List Bool, x.length = 10 → y.length = 10 →
    (∀ i ∈ D, x.getD i false = y.getD i false) →
    ∀ k ∈ Q, (W gs x).getD k false = (W gs y).getD k false

def signedTracks (gs : List Gate) (Q D : Finset ℕ) : Prop :=
  ∀ sign : ℕ → Bool, ∃ selected : ℕ → Bool,
    ∀ x y : List Bool, x.length = 10 → y.length = 10 →
      (∀ i ∈ D, ordered (selected i) (x.getD i false) (y.getD i false)) →
      ∀ k ∈ Q, ordered (sign k) ((W gs x).getD k false) ((W gs y).getD k false)

theorem signed_support (gs : List Gate) (legal : FanInTwo ⟨gs,0⟩) (Q : Finset ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.range 10 ∧ D.card ≤ Q.card + expense gs ∧
      tracks gs Q D ∧ (D.card = Q.card + expense gs → signedTracks gs Q D) := by
  classical
  induction gs using List.reverseRecOn generalizing Q with
  | nil =>
    let D := Q.filter (· < 10)
    have small : D ⊆ Finset.range 10 := fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    refine ⟨D,small,?_,?_,?_⟩
    · simpa [expense] using Finset.card_le_card (Finset.filter_subset (s:=Q) (·<10))
    · intro x y lx ly h i hi
      change x.getD i false = y.getD i false
      by_cases key : i<10
      · exact h i (Finset.mem_filter.mpr ⟨hi,key⟩)
      · rw [getD_big _ _ (by omega),getD_big _ _ (by omega)]
    · intro _ sign
      refine ⟨sign,?_⟩
      intro x y lx ly h i hi
      change ordered (sign i) (x.getD i false) (y.getD i false)
      by_cases key : i<10
      · exact h i (Finset.mem_filter.mpr ⟨hi,key⟩)
      · rw [getD_big _ _ (by omega),getD_big _ _ (by omega)]
        exact ordered_refl _ _
  | append_singleton gs g ih =>
    let k := 10+gs.length
    let P := (parents g).toFinset
    let E := Q.erase k ∪ (if k ∈ Q then P else ∅)
    have fit := legal g (by simp)
    have gf : g.inputs.length ≤ 2 := fit.2
    have go : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      simpa [Set.mem_insert_iff] using fit.1
    have pc : P.card ≤ gain g + 1 := parents_count g gf
    have count : E.card ≤ Q.card + gain g := by
      dsimp only [E]
      split
      · rename_i yes
        have er := Finset.card_erase_of_mem yes
        have uq := Finset.card_union_le (Q.erase k) P
        have positive := Finset.card_pos.mpr ⟨k,yes⟩
        omega
      · simp only [Finset.union_empty]
        have le := Finset.card_le_card (Finset.erase_subset k Q)
        omega
    obtain ⟨D,small,size,eqTrack,signTrack⟩ := ih (fun h hh => legal h (by simp [hh])) E
    have cost : expense (gs++[g]) = expense gs + gain g := by simp [expense]
    have lookup (x : List Bool) (lx : x.length = 10) (i : ℕ) (hi : i ≠ k) :
        (W (gs++[g]) x).getD i false = (W gs x).getD i false := by
      have len : (W gs x).length = k := by simp [W_len,lx,k]
      rw [W_snoc,stp,getD_other _ _ _ (by rwa [len])]
    have atGate (x : List Bool) (lx : x.length = 10) :
        (W (gs++[g]) x).getD k false = outputValue g (W gs x) := by
      have len : (W gs x).length = k := by simp [W_len,lx,k]
      rw [W_snoc,stp,← len,getD_len,actual_output]
    refine ⟨D,small,by omega,?_,?_⟩
    · intro x y lx ly agree i hi
      by_cases eq : i = k
      · subst i
        rw [atGate x lx,atGate y ly]
        unfold outputValue
        congr 1
        apply List.map_congr_left
        intro j hj
        have inP : j ∈ P := List.mem_toFinset.mpr hj
        exact eqTrack x y lx ly agree j (Finset.mem_union_right _ (by simp [hi,inP]))
      · rw [lookup x lx i eq,lookup y ly i eq]
        exact eqTrack x y lx ly agree i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hi⟩))
    · intro tight
      have es : E.card = Q.card + gain g := by omega
      have dt : D.card = E.card + expense gs := by omega
      intro sign
      by_cases yes : k ∈ Q
      · have apart (i : ℕ) (hi : i ∈ Q.erase k) : i ∉ P := by
          intro both
          have pos := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,both⟩⟩
          have f := Finset.card_union_add_card_inter (Q.erase k) P
          have er := Finset.card_erase_of_mem yes
          have nonzero := Finset.card_pos.mpr ⟨k,yes⟩
          have ec : E.card = (Q.erase k ∪ P).card := by simp [E,yes]
          omega
        let next (i : ℕ) := if i ∈ P then forward g (sign k) else sign i
        obtain ⟨sel,propagate⟩ := signTrack dt next
        refine ⟨sel,?_⟩
        intro x y lx ly agree i hi
        by_cases eq : i = k
        · subst i
          rw [atGate x lx,atGate y ly]
          apply output_order g go
          intro j hj
          have jP : j ∈ P := by simpa [P] using hj
          have jE : j ∈ E := Finset.mem_union_right _ (by simp [yes,jP])
          simpa [next,jP] using propagate x y lx ly agree j jE
        · rw [lookup x lx i eq,lookup y ly i eq]
          have hErase := Finset.mem_erase.mpr ⟨eq,hi⟩
          have hE : i ∈ E := Finset.mem_union_left _ hErase
          simpa [next,apart i hErase] using propagate x y lx ly agree i hE
      · obtain ⟨sel,propagate⟩ := signTrack dt sign
        refine ⟨sel,?_⟩
        intro x y lx ly agree i hi
        have eq : i ≠ k := fun h => yes (h ▸ hi)
        rw [lookup x lx i eq,lookup y ly i eq]
        exact propagate x y lx ly agree i (by simp [E,yes,hi])

def conflictPairs : Finset (Fin 10 × Fin 10) := {
  (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4),
  (5,6), (5,7), (5,8), (5,9), (6,7), (6,8), (6,9), (7,8), (7,9), (8,9)}

def separates (D : Finset ℕ) : Prop :=
  ∀ p ∈ conflictPairs, p.1.val ∈ D ∨ p.2.val ∈ D

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma pairExamples : ∀ p ∈ conflictPairs, ∃ u v u' v' : Fin 5,
    target u v ≠ target u' v' ∧
    ∀ i : Fin 10, i ≠ p.1 → i ≠ p.2 →
      (oneEach u v).getD i.val false = (oneEach u' v').getD i.val false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma supportSize : ∀ D ∈ (Finset.range 10).powerset,
    (∀ p ∈ conflictPairs, p.1.val ∈ D ∨ p.2.val ∈ D) →
    7 ≤ D.card ∧ (D.card ≤ 7 → 0 ∉ D ∧ 1 ∉ D) := by
  decide +kernel

lemma mustSeparate (C : Circuit) (correct : Represents target C) (D : Finset ℕ)
    (hD : D ⊆ Finset.range 10) (track : tracks C.gates {C.output} D) :
    separates D := by
  intro p hp
  by_contra bad
  push Not at bad
  obtain ⟨u,v,u',v',diff,agree⟩ := pairExamples p hp
  have same : ∀ i ∈ D, (oneEach u v).getD i false = (oneEach u' v').getD i false := by
    intro i hi
    have bound := Finset.mem_range.mp (hD hi)
    refine agree ⟨i,bound⟩ ?_ ?_
    · intro eq
      exact bad.1 ((congrArg Fin.val eq) ▸ hi)
    · intro eq
      exact bad.2 ((congrArg Fin.val eq) ▸ hi)
  have outputs := track (oneEach u v) (oneEach u' v') (oe_len u v) (oe_len u' v') same
    C.output (Finset.mem_singleton_self _)
  change C.eval (oneEach u v) = C.eval (oneEach u' v') at outputs
  exact diff ((correct u v).symm.trans (outputs.trans (correct u' v')))

lemma rawRowDifference : ∀ (v : Fin 5) (i : Fin 10), i.val ≠ 0 → i.val ≠ 2 →
    (oneEach (n := 5) (m := 5) 0 v).getD i.val false = (oneEach (n := 5) (m := 5) 2 v).getD i.val false := by
  decide +kernel

lemma midpoint_forward :
    ordered true ((oneEach (n := 5) (m := 5) 0 0).getD 2 false) ((oneEach (n := 5) (m := 5) 2 0).getD 2 false) := by unfold ordered; decide +kernel
lemma midpoint_backward :
    ordered false ((oneEach (n := 5) (m := 5) 2 1).getD 2 false) ((oneEach (n := 5) (m := 5) 0 1).getD 2 false) := by unfold ordered; decide +kernel
lemma not_forward : ¬ ordered true (target 0 0) (target 2 0) := by unfold ordered; decide +kernel
lemma not_backward : ¬ ordered true (target 2 1) (target 0 1) := by unfold ordered; decide +kernel

lemma signedContradiction (C : Circuit) (legal : FanInTwo C) (short : C.size ≤ 7)
    (correct : Represents target C) : False := by
  by_cases used : ∃ g ∈ C.gates, g.op = GateOp.not
  · have cost := expense_lt_of_not C.gates used
    change C.gates.length ≤ 7 at short
    obtain ⟨D,inside,floor,track,signed⟩ := signed_support C.gates legal {C.output}
    have constraints := mustSeparate C correct D inside track
    have limits := supportSize D (Finset.mem_powerset.mpr inside) constraints
    simp only [Finset.card_singleton] at floor
    have cap : D.card ≤ 7 := by omega
    have missing : 0 ∉ D := (limits.2 cap).1
    have tight : D.card = ({C.output} : Finset ℕ).card + expense C.gates := by simp; omega
    obtain ⟨sign,pipe⟩ := signed tight (fun _ => true)
    by_cases s : sign 2 = true
    · have ineq : ∀ i ∈ D, ordered (sign i)
          ((oneEach (n := 5) (m := 5) 0 0).getD i false) ((oneEach (n := 5) (m := 5) 2 0).getD i false) := by
        intro i hi
        by_cases key : i=2
        · subst i
          simpa only [s] using midpoint_forward
        · have same := rawRowDifference 0 ⟨i,Finset.mem_range.mp (inside hi)⟩
              (fun eq => missing (eq ▸ hi)) key
          rw [same]
          exact ordered_refl _ _
      have bad := pipe (oneEach (n := 5) (m := 5) 0 0) (oneEach (n := 5) (m := 5) 2 0) (oe_len 0 0) (oe_len 2 0) ineq
        C.output (Finset.mem_singleton_self _)
      change ordered true (C.eval (oneEach (n := 5) (m := 5) 0 0)) (C.eval (oneEach (n := 5) (m := 5) 2 0)) at bad
      rw [correct 0 0,correct 2 0] at bad
      exact not_forward bad
    · have sg : sign 2 = false := Bool.eq_false_of_not_eq_true s
      have ineq : ∀ i ∈ D, ordered (sign i)
          ((oneEach (n := 5) (m := 5) 2 1).getD i false) ((oneEach (n := 5) (m := 5) 0 1).getD i false) := by
        intro i hi
        by_cases key : i=2
        · subst i
          simpa only [sg] using midpoint_backward
        · have same := rawRowDifference 1 ⟨i,Finset.mem_range.mp (inside hi)⟩
              (fun eq => missing (eq ▸ hi)) key
          rw [same]
          exact ordered_refl _ _
      have bad := pipe (oneEach (n := 5) (m := 5) 2 1) (oneEach (n := 5) (m := 5) 0 1) (oe_len 2 1) (oe_len 0 1) ineq
        C.output (Finset.mem_singleton_self _)
      change ordered true (C.eval (oneEach (n := 5) (m := 5) 2 1)) (C.eval (oneEach (n := 5) (m := 5) 0 1)) at bad
      rw [correct 2 1,correct 0 1] at bad
      exact not_backward bad
  · have onlyMono : Monotone2 C := by
      intro g hg
      obtain ⟨cases,fit⟩ := legal g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at cases
      exact ⟨cases.elim Or.inl (fun h => h.elim Or.inr (fun z => (used ⟨g,hg,z⟩).elim)),fit⟩
    exact contradiction C onlyMono short correct

end PEqualNP.Outside.L_meta_75656

theorem PEqualNP.Outside.L_meta_75656 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8521761 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, legal, _, short, correct⟩
  exact PEqualNP.Outside.L_meta_75656.signedContradiction C legal short correct
