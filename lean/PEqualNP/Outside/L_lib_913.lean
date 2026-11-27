import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_913

section

variable {v m : ℕ} (t : ℕ) (ends : Fin m → Fin v × Fin v)

def wv (z : Fin m × Bool) : ℕ := if z.2 then (ends z.1).2.val else (ends z.1).1.val

lemma wv_lt (z : Fin m × Bool) : wv ends z < v := by
  unfold wv; split
  · exact (ends z.1).2.isLt
  · exact (ends z.1).1.isLt

def tri (z : Fin m × Bool) : Finset ℕ :=
  {v + 2 * z.1.val, v + 2 * z.1.val + 1, if z.2 then (ends z.1).2.val else (ends z.1).1.val}

lemma mem_tri (z : Fin m × Bool) (x : ℕ) :
    x ∈ tri ends z ↔ x = v + 2 * z.1.val ∨ x = v + 2 * z.1.val + 1 ∨ x = wv ends z := by
  simp [tri, wv]

lemma wv_ne (hne : ∀ e, (ends e).1 ≠ (ends e).2) (e : Fin m) (b : Bool) :
    wv ends (e, !b) ≠ wv ends (e, b) := by
  intro h
  apply hne e
  cases b <;> simp [wv] at h <;> exact Fin.ext (by omega)

lemma tri_inj (hne : ∀ e, (ends e).1 ≠ (ends e).2) : Function.Injective (tri ends) := by
  intro z z' h
  have m1 : v + 2 * z.1.val ∈ tri ends z' := h ▸ (mem_tri ends z _).2 (Or.inl rfl)
  have m2 : v + 2 * z.1.val + 1 ∈ tri ends z' := h ▸ (mem_tri ends z _).2 (Or.inr (Or.inl rfl))
  have m3 : wv ends z ∈ tri ends z' := h ▸ (mem_tri ends z _).2 (Or.inr (Or.inr rfl))
  rw [mem_tri] at m1 m2 m3
  have l1 := wv_lt ends z
  have l2 := wv_lt ends z'
  have he : z.1 = z'.1 := Fin.ext (by omega)
  obtain ⟨e, b⟩ := z
  obtain ⟨e', b'⟩ := z'
  simp only at he
  subst he
  have hb : wv ends (e, b) = wv ends (e, b') := by omega
  cases b <;> cases b'
  · rfl
  · exact absurd hb.symm (wv_ne ends hne e false)
  · exact absurd hb (wv_ne ends hne e false)
  · rfl

def tsts : Finset (Finset ℕ) := Finset.univ.image (tri ends)

lemma card_tri (z : Fin m × Bool) : (tri ends z).card = 3 := by
  have l := wv_lt ends z
  unfold tri
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    change ¬ (v + 2 * z.1.val + 1 = wv ends z)
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    change ¬ (v + 2 * z.1.val = v + 2 * z.1.val + 1 ∨ v + 2 * z.1.val = wv ends z)
    omega

lemma twin_filter (hne : ∀ e, (ends e).1 ≠ (ends e).2) (z : Fin m × Bool) :
    (tsts ends).filter (fun T => T ≠ tri ends z ∧ (T ∩ tri ends z).card = 2) =
      {tri ends (z.1, !z.2)} := by
  ext T
  simp only [Finset.mem_filter, tsts, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨z', rfl⟩, hne', hc⟩
    by_cases h1 : z'.1 = z.1
    · obtain ⟨e', b'⟩ := z'
      obtain ⟨e, b⟩ := z
      simp only at h1
      subst h1
      cases b <;> cases b' <;> simp_all
    · exfalso
      have hsub : tri ends z' ∩ tri ends z ⊆ {wv ends z} := by
        intro x hx
        rw [Finset.mem_inter, mem_tri, mem_tri] at hx
        have l1 := wv_lt ends z
        have l2 := wv_lt ends z'
        have : z'.1.val ≠ z.1.val := fun h => h1 (Fin.ext h)
        rw [Finset.mem_singleton]
        try simp only [Prod.mk.eta] at *
        omega
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  · rintro rfl
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · intro h
      have := tri_inj ends hne h
      cases z with
      | mk e b => cases b <;> simp at this
    · obtain ⟨e, b⟩ := z
      have hw := wv_ne ends hne e b
      have : tri ends (e, !b) ∩ tri ends (e, b) = {v + 2 * e.val, v + 2 * e.val + 1} := by
        ext x
        rw [Finset.mem_inter, mem_tri, mem_tri, Finset.mem_insert, Finset.mem_singleton]
        have l1 := wv_lt ends (e, b)
        have l2 := wv_lt ends (e, !b)
        try dsimp only at *
        omega
      simp only
      rw [this, Finset.card_insert_of_notMem, Finset.card_singleton]
      simp

def pr (e : Fin m) : Fin (v + 2 * m + t) := ⟨v + 2 * e.val, by have := e.isLt; omega⟩
def pr' (e : Fin m) : Fin (v + 2 * m + t) := ⟨v + 2 * e.val + 1, by have := e.isLt; omega⟩
def A (e : Fin m) : Fin (v + 2 * m + t) := ⟨(ends e).1.val, by have := (ends e).1.isLt; omega⟩
def B (e : Fin m) : Fin (v + 2 * m + t) := ⟨(ends e).2.val, by have := (ends e).2.isLt; omega⟩

def winsP (P : Equiv.Perm (Fin (v + 2 * m + t))) : Prop :=
  Function.Involutive P ∧
    ∀ R ∈ tsts ends, ∃ u : Fin (v + 2 * m + t), u.val ∈ R ∧ (P u).val ∈ R ∧ P u ≠ u

def actv (P : Equiv.Perm (Fin (v + 2 * m + t))) : Finset (Fin m) :=
  Finset.univ.filter (fun e : Fin m =>
    ¬ ∃ u : Fin (v + 2 * m + t), u.val = v + 2 * e.val ∧ (P u).val = v + 2 * e.val + 1)

def Good (S : Finset (Fin m)) (P : Equiv.Perm (Fin (v + 2 * m + t))) : Prop :=
  Function.Involutive P ∧ ∀ e : Fin m,
    (e ∉ S → P (pr t e) = pr' t e) ∧
    (e ∈ S → (P (pr t e) = A t ends e ∧ P (pr' t e) = B t ends e) ∨
              (P (pr t e) = B t ends e ∧ P (pr' t e) = A t ends e))

def verts (e : Fin m) : Finset (Fin v) := {(ends e).1, (ends e).2}

def isMatch (S : Finset (Fin m)) : Prop :=
  ∀ e ∈ S, ∀ g ∈ S, e ≠ g → Disjoint (verts ends e) (verts ends g)

lemma A_ne_B (hne : ∀ e, (ends e).1 ≠ (ends e).2) (e : Fin m) : A t ends e ≠ B t ends e := by
  intro h
  apply hne e
  exact Fin.ext (by simpa [A, B] using congrArg Fin.val h)

lemma mem_active (P : Equiv.Perm (Fin (v + 2 * m + t))) (e : Fin m) :
    e ∈ actv t P ↔ P (pr t e) ≠ pr' t e := by
  simp only [actv, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro h h'
    exact h ⟨pr t e, rfl, by rw [h']; rfl⟩
  · rintro h ⟨u, hu, hPu⟩
    apply h
    have : u = pr t e := Fin.ext hu
    subst this
    exact Fin.ext hPu

lemma tri_cond (P : Equiv.Perm (Fin (v + 2 * m + t))) (hP : Function.Involutive P)
    (e : Fin m) (b : Bool) :
    (∃ u : Fin (v + 2 * m + t), u.val ∈ tri ends (e, b) ∧ (P u).val ∈ tri ends (e, b) ∧ P u ≠ u) ↔
      (P (pr t e) = pr' t e ∨ P (pr t e) = (if b then B t ends e else A t ends e) ∨
        P (pr' t e) = (if b then B t ends e else A t ends e)) := by
  set W : Fin (v + 2 * m + t) := if b then B t ends e else A t ends e with hW
  have hWv : W.val = wv ends (e, b) := by
    rw [hW]; cases b <;> rfl
  have hl := wv_lt ends (e, b)
  have memx : ∀ x : Fin (v + 2 * m + t), x.val ∈ tri ends (e, b) ↔
      x = pr t e ∨ x = pr' t e ∨ x = W := by
    intro x
    rw [mem_tri]
    simp only [Fin.ext_iff, pr, pr', hWv]
  have d1 : pr (v := v) t e ≠ pr' t e := by simp [pr, pr', Fin.ext_iff]
  have d2 : pr (v := v) t e ≠ W := by rw [Ne, Fin.ext_iff, hWv]; simp [pr]; omega
  have d3 : pr' (v := v) t e ≠ W := by rw [Ne, Fin.ext_iff, hWv]; simp [pr']; omega
  simp only [memx]
  constructor
  · rintro ⟨u, hu, hPu, hne⟩
    rcases hu with rfl | rfl | rfl
    · rcases hPu with h | h | h
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hPu with h | h | h
      · left; rw [← h, hP]
      · exact absurd h hne
      · exact Or.inr (Or.inr h)
    · rcases hPu with h | h | h
      · right; left; rw [← h, hP]
      · right; right; rw [← h, hP]
      · exact absurd h hne
  · rintro (h | h | h)
    · exact ⟨pr t e, Or.inl rfl, Or.inr (Or.inl h), by rw [h]; exact d1.symm⟩
    · exact ⟨pr t e, Or.inl rfl, Or.inr (Or.inr h), by rw [h]; exact d2.symm⟩
    · exact ⟨pr' t e, Or.inr (Or.inl rfl), Or.inr (Or.inr h), by rw [h]; exact d3.symm⟩

lemma wins_iff (hne : ∀ e, (ends e).1 ≠ (ends e).2) (S : Finset (Fin m))
    (P : Equiv.Perm (Fin (v + 2 * m + t))) :
    (winsP t ends P ∧ actv t P = S) ↔ Good t ends S P := by
  have hAB := A_ne_B t ends hne
  have prA : ∀ e g, pr' t e ≠ A t ends g := by
    intro e g h; have := congrArg Fin.val h; simp [pr', A] at this; have := (ends g).1.isLt; omega
  have prB : ∀ e g, pr' t e ≠ B t ends g := by
    intro e g h; have := congrArg Fin.val h; simp [pr', B] at this; have := (ends g).2.isLt; omega
  constructor
  · rintro ⟨⟨hP, hw⟩, hS⟩
    refine ⟨hP, fun e => ?_⟩
    have c1 := (tri_cond t ends P hP e true).1 (hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have c0 := (tri_cond t ends P hP e false).1 (hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp only [if_true, Bool.false_eq_true, if_false] at c1 c0
    have ha := mem_active t P e
    rw [hS] at ha
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'; exact h (ha.2 h')
    · have h' := ha.1 h
      have := hAB e
      rcases c1 with c1 | c1 | c1
      · exact absurd c1 h'
      · rcases c0 with c0 | c0 | c0
        · exact absurd c0 h'
        · exact absurd (c0.symm.trans c1) this
        · exact Or.inr ⟨c1, c0⟩
      · rcases c0 with c0 | c0 | c0
        · exact absurd c0 h'
        · exact Or.inl ⟨c0, c1⟩
        · exact absurd (c0.symm.trans c1) this
  · rintro ⟨hP, hG⟩
    refine ⟨⟨hP, ?_⟩, ?_⟩
    · intro R hR
      obtain ⟨⟨e, b⟩, -, rfl⟩ := Finset.mem_image.1 hR
      rw [tri_cond t ends P hP e b]
      by_cases he : e ∈ S
      · rcases (hG e).2 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;> simp [h1, h2]
      · exact Or.inl ((hG e).1 he)
    · ext e
      rw [mem_active]
      by_cases he : e ∈ S
      · simp only [he, iff_true]
        rcases (hG e).2 he with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact (prA e e).symm
        · rw [h1]; exact (prB e e).symm
      · simp only [he, iff_false, not_not]
        exact (hG e).1 he

lemma good_matching (S : Finset (Fin m)) (P : Equiv.Perm (Fin (v + 2 * m + t)))
    (h : Good t ends S P) : isMatch ends S := by
  intro e he g hg heg
  rw [Finset.disjoint_left]
  intro w hwe hwg
  have hit : ∀ f ∈ S, ∀ w ∈ verts ends f, ∃ x, (x = pr t f ∨ x = pr' t f) ∧
      P x = ⟨w.val, by have := w.isLt; omega⟩ := by
    intro f hf w hw
    simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases (h.2 f).2 hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl
    · exact ⟨_, Or.inl rfl, h1⟩
    · exact ⟨_, Or.inr rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
    · exact ⟨_, Or.inl rfl, h1⟩
  obtain ⟨x, hx, hPx⟩ := hit e he w hwe
  obtain ⟨y, hy, hPy⟩ := hit g hg w hwg
  have hxy : x = y := P.injective (hPx.trans hPy.symm)
  subst hxy
  apply heg
  apply Fin.ext
  rcases hx with rfl | rfl <;> rcases hy with h | h <;>
    · have := congrArg Fin.val h; simp [pr, pr'] at this; omega

lemma pr_inj : Function.Injective (pr (v := v) (m := m) t) := by
  intro e g h; apply Fin.ext; have := congrArg Fin.val h; simp only [pr] at this; omega

lemma pr'_inj : Function.Injective (pr' (v := v) (m := m) t) := by
  intro e g h; apply Fin.ext; have := congrArg Fin.val h; simp only [pr'] at this; omega

lemma pr_ne_pr' (e g : Fin m) : pr (v := v) t e ≠ pr' t g := by
  intro h; have := congrArg Fin.val h; simp only [pr, pr'] at this; omega

lemma pr_ne_A (e g : Fin m) : pr t e ≠ A t ends g := by
  intro h; have := congrArg Fin.val h; have := (ends g).1.isLt; simp only [pr, A] at *; omega

lemma pr_ne_B (e g : Fin m) : pr t e ≠ B t ends g := by
  intro h; have := congrArg Fin.val h; have := (ends g).2.isLt; simp only [pr, B] at *; omega

lemma pr'_ne_A (e g : Fin m) : pr' t e ≠ A t ends g := by
  intro h; have := congrArg Fin.val h; have := (ends g).1.isLt; simp only [pr', A] at *; omega

lemma pr'_ne_B (e g : Fin m) : pr' t e ≠ B t ends g := by
  intro h; have := congrArg Fin.val h; have := (ends g).2.isLt; simp only [pr', B] at *; omega

variable {S : Finset (Fin m)}

lemma A_injOn (hM : isMatch ends S) : ∀ e ∈ S, ∀ g ∈ S, A t ends e = A t ends g → e = g := by
  intro e he g hg h
  by_contra heg
  have h' : (ends e).1 = (ends g).1 := Fin.ext (by simpa [A] using congrArg Fin.val h)
  exact Finset.disjoint_left.1 (hM e he g hg heg)
    (show (ends e).1 ∈ verts ends e by simp [verts]) (by simp [verts, h'])

lemma B_injOn (hM : isMatch ends S) : ∀ e ∈ S, ∀ g ∈ S, B t ends e = B t ends g → e = g := by
  intro e he g hg h
  by_contra heg
  have h' : (ends e).2 = (ends g).2 := Fin.ext (by simpa [B] using congrArg Fin.val h)
  exact Finset.disjoint_left.1 (hM e he g hg heg)
    (show (ends e).2 ∈ verts ends e by simp [verts]) (by simp [verts, h'])

lemma A_ne_B' (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∀ e ∈ S, ∀ g ∈ S, A t ends e ≠ B t ends g := by
  intro e he g hg h
  by_cases heg : e = g
  · subst heg; exact A_ne_B t ends hne e h
  · have h' : (ends e).1 = (ends g).2 := Fin.ext (by simpa [A, B] using congrArg Fin.val h)
    exact Finset.disjoint_left.1 (hM e he g hg heg)
      (show (ends e).1 ∈ verts ends e by simp [verts]) (by simp [verts, h'])

def D (S : Finset (Fin m)) : Finset (Fin (v + 2 * m + t)) :=
  (Finset.univ.image (pr t) ∪ Finset.univ.image (pr' t)) ∪ (S.image (A t ends) ∪ S.image (B t ends))

lemma mem_D (x : Fin (v + 2 * m + t)) : x ∈ D t ends S ↔
    ((∃ e, x = pr t e) ∨ (∃ e, x = pr' t e)) ∨ ((∃ e ∈ S, x = A t ends e) ∨ (∃ e ∈ S, x = B t ends e)) := by
  simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨e, h⟩ | ⟨e, h⟩) | (⟨e, he, h⟩ | ⟨e, he, h⟩))
    · exact Or.inl (Or.inl ⟨e, h.symm⟩)
    · exact Or.inl (Or.inr ⟨e, h.symm⟩)
    · exact Or.inr (Or.inl ⟨e, he, h.symm⟩)
    · exact Or.inr (Or.inr ⟨e, he, h.symm⟩)
  · rintro ((⟨e, h⟩ | ⟨e, h⟩) | (⟨e, he, h⟩ | ⟨e, he, h⟩))
    · exact Or.inl (Or.inl ⟨e, h.symm⟩)
    · exact Or.inl (Or.inr ⟨e, h.symm⟩)
    · exact Or.inr (Or.inl ⟨e, he, h.symm⟩)
    · exact Or.inr (Or.inr ⟨e, he, h.symm⟩)

lemma pr_mem (e : Fin m) : pr t e ∈ D t ends S := (mem_D t ends _).2 (Or.inl (Or.inl ⟨e, rfl⟩))
lemma pr'_mem (e : Fin m) : pr' t e ∈ D t ends S := (mem_D t ends _).2 (Or.inl (Or.inr ⟨e, rfl⟩))
lemma A_mem {e : Fin m} (he : e ∈ S) : A t ends e ∈ D t ends S :=
  (mem_D t ends _).2 (Or.inr (Or.inl ⟨e, he, rfl⟩))
lemma B_mem {e : Fin m} (he : e ∈ S) : B t ends e ∈ D t ends S :=
  (mem_D t ends _).2 (Or.inr (Or.inr ⟨e, he, rfl⟩))

open Classical in
noncomputable def sig (S : Finset (Fin m)) (c : Fin m → Bool) (x : Fin (v + 2 * m + t)) :
    Fin (v + 2 * m + t) :=
  if h0 : ∃ e, x = pr t e then
    (if h0.choose ∈ S then (if c h0.choose then A t ends h0.choose else B t ends h0.choose)
      else pr' t h0.choose)
  else if h1 : ∃ e, x = pr' t e then
    (if h1.choose ∈ S then (if c h1.choose then B t ends h1.choose else A t ends h1.choose)
      else pr t h1.choose)
  else if h2 : ∃ e ∈ S, x = A t ends e then
    (if c h2.choose then pr t h2.choose else pr' t h2.choose)
  else if h3 : ∃ e ∈ S, x = B t ends e then
    (if c h3.choose then pr' t h3.choose else pr t h3.choose)
  else x

lemma sig_pr (c : Fin m → Bool) (e : Fin m) : sig t ends S c (pr t e) =
    if e ∈ S then (if c e then A t ends e else B t ends e) else pr' t e := by
  have h0 : ∃ e', pr (v := v) t e = pr t e' := ⟨e, rfl⟩
  have hc : h0.choose = e := (pr_inj t h0.choose_spec).symm
  rw [sig, dif_pos h0, hc]

lemma sig_pr' (c : Fin m → Bool) (e : Fin m) : sig t ends S c (pr' t e) =
    if e ∈ S then (if c e then B t ends e else A t ends e) else pr t e := by
  have hn0 : ¬ ∃ e', pr' (v := v) t e = pr t e' := by rintro ⟨e', h⟩; exact pr_ne_pr' t e' e h.symm
  have h1 : ∃ e', pr' (v := v) t e = pr' t e' := ⟨e, rfl⟩
  have hc : h1.choose = e := (pr'_inj t h1.choose_spec).symm
  rw [sig, dif_neg hn0, dif_pos h1, hc]

lemma sig_A (hM : isMatch ends S) (c : Fin m → Bool) {e : Fin m} (he : e ∈ S) :
    sig t ends S c (A t ends e) = if c e then pr t e else pr' t e := by
  have hn0 : ¬ ∃ e', A t ends e = pr t e' := by rintro ⟨e', h⟩; exact pr_ne_A t ends e' e h.symm
  have hn1 : ¬ ∃ e', A t ends e = pr' t e' := by rintro ⟨e', h⟩; exact pr'_ne_A t ends e' e h.symm
  have h2 : ∃ e' ∈ S, A t ends e = A t ends e' := ⟨e, he, rfl⟩
  have hc : h2.choose = e := A_injOn t ends hM _ h2.choose_spec.1 e he h2.choose_spec.2.symm
  rw [sig, dif_neg hn0, dif_neg hn1, dif_pos h2, hc]

lemma sig_B (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) (c : Fin m → Bool)
    {e : Fin m} (he : e ∈ S) :
    sig t ends S c (B t ends e) = if c e then pr' t e else pr t e := by
  have hn0 : ¬ ∃ e', B t ends e = pr t e' := by rintro ⟨e', h⟩; exact pr_ne_B t ends e' e h.symm
  have hn1 : ¬ ∃ e', B t ends e = pr' t e' := by rintro ⟨e', h⟩; exact pr'_ne_B t ends e' e h.symm
  have hn2 : ¬ ∃ e' ∈ S, B t ends e = A t ends e' := by
    rintro ⟨e', he', h⟩; exact A_ne_B' t ends hM hne e' he' e he h.symm
  have h3 : ∃ e' ∈ S, B t ends e = B t ends e' := ⟨e, he, rfl⟩
  have hc : h3.choose = e := B_injOn t ends hM _ h3.choose_spec.1 e he h3.choose_spec.2.symm
  rw [sig, dif_neg hn0, dif_neg hn1, dif_neg hn2, dif_pos h3, hc]

lemma sig_mem_inv (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) (c : Fin m → Bool)
    (x : Fin (v + 2 * m + t)) (hx : x ∈ D t ends S) :
    sig t ends S c x ∈ D t ends S ∧ sig t ends S c (sig t ends S c x) = x := by
  rw [mem_D] at hx
  rcases hx with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
  · by_cases he : e ∈ S
    · cases hce : c e <;>
        simp [sig_pr, sig_A t ends hM c he, sig_B t ends hM hne c he, he, hce, A_mem, B_mem]
    · simp [sig_pr, sig_pr', he, pr'_mem]
  · by_cases he : e ∈ S
    · cases hce : c e <;>
        simp [sig_pr', sig_A t ends hM c he, sig_B t ends hM hne c he, he, hce, A_mem, B_mem]
    · simp [sig_pr, sig_pr', he, pr_mem]
  · cases hce : c e <;> simp [sig_pr, sig_pr', sig_A t ends hM c he, he, hce, pr_mem, pr'_mem]
  · cases hce : c e <;> simp [sig_pr, sig_pr', sig_B t ends hM hne c he, he, hce, pr_mem, pr'_mem]

noncomputable def ff (S : Finset (Fin m)) (c : Fin m → Bool) (Q : Equiv.Perm {x // x ∉ D t ends S})
    (x : Fin (v + 2 * m + t)) : Fin (v + 2 * m + t) :=
  if h : x ∈ D t ends S then sig t ends S c x else (Q ⟨x, h⟩).val

lemma ff_in (c : Fin m → Bool) (Q : Equiv.Perm {x // x ∉ D t ends S}) {x : Fin (v + 2 * m + t)}
    (hx : x ∈ D t ends S) : ff t ends S c Q x = sig t ends S c x := by
  rw [ff, dif_pos hx]

lemma ff_out (c : Fin m → Bool) (Q : Equiv.Perm {x // x ∉ D t ends S}) {x : Fin (v + 2 * m + t)}
    (hx : x ∉ D t ends S) : ff t ends S c Q x = (Q ⟨x, hx⟩).val := by
  rw [ff, dif_neg hx]

lemma ff_inv (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) (c : Fin m → Bool)
    (Q : Equiv.Perm {x // x ∉ D t ends S}) (hQ : Function.Involutive Q) :
    Function.Involutive (ff t ends S c Q) := by
  intro x
  by_cases hx : x ∈ D t ends S
  · obtain ⟨h1, h2⟩ := sig_mem_inv t ends hM hne c x hx
    rw [ff_in t ends c Q hx, ff_in t ends c Q h1, h2]
  · have hq := (Q ⟨x, hx⟩).2
    rw [ff_out t ends c Q hx, ff_out t ends c Q hq]
    simp only [Subtype.coe_eta]
    rw [hQ]

lemma good_maps (P : Equiv.Perm (Fin (v + 2 * m + t))) (hG : Good t ends S P)
    (x : Fin (v + 2 * m + t)) (hx : x ∈ D t ends S) : P x ∈ D t ends S := by
  rw [mem_D] at hx
  rcases hx with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
  · by_cases he : e ∈ S
    · rcases (hG.2 e).2 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; exact A_mem t ends he
      · rw [h1]; exact B_mem t ends he
    · rw [(hG.2 e).1 he]; exact pr'_mem t ends e
  · by_cases he : e ∈ S
    · rcases (hG.2 e).2 he with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact B_mem t ends he
      · rw [h2]; exact A_mem t ends he
    · have h := (hG.2 e).1 he
      rw [← h, hG.1]; exact pr_mem t ends e
  · rcases (hG.2 e).2 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [← h1, hG.1]; exact pr_mem t ends e
    · rw [← h2, hG.1]; exact pr'_mem t ends e
  · rcases (hG.2 e).2 he with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [← h2, hG.1]; exact pr'_mem t ends e
    · rw [← h1, hG.1]; exact pr_mem t ends e

lemma good_compl (P : Equiv.Perm (Fin (v + 2 * m + t))) (hG : Good t ends S P)
    (x : Fin (v + 2 * m + t)) (hx : x ∉ D t ends S) : P x ∉ D t ends S := by
  intro h
  apply hx
  have := good_maps t ends P hG (P x) h
  rwa [hG.1] at this

def restr (P : Equiv.Perm (Fin (v + 2 * m + t))) (hG : Good t ends S P) :
    Equiv.Perm {x // x ∉ D t ends S} :=
  Function.Involutive.toPerm (fun y => ⟨P y.1, good_compl t ends P hG y.1 y.2⟩)
    (fun y => Subtype.ext (hG.1 y.1))

def cc (S : Finset (Fin m)) (c : {e // e ∈ S} → Bool) (e : Fin m) : Bool :=
  if h : e ∈ S then c ⟨e, h⟩ else false

lemma good_psi (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) (c : Fin m → Bool)
    (Q : Equiv.Perm {x // x ∉ D t ends S}) (hQ : Function.Involutive Q) :
    Good t ends S (Function.Involutive.toPerm _ (ff_inv t ends hM hne c Q hQ)) := by
  refine ⟨ff_inv t ends hM hne c Q hQ, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · show ff t ends S c Q (pr t e) = pr' t e
    rw [ff_in t ends c Q (pr_mem t ends e), sig_pr, if_neg he]
  · show (ff t ends S c Q (pr t e) = A t ends e ∧ ff t ends S c Q (pr' t e) = B t ends e) ∨
      (ff t ends S c Q (pr t e) = B t ends e ∧ ff t ends S c Q (pr' t e) = A t ends e)
    rw [ff_in t ends c Q (pr_mem t ends e), ff_in t ends c Q (pr'_mem t ends e), sig_pr, sig_pr',
      if_pos he, if_pos he]
    cases c e <;> simp

noncomputable def equivGood (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) :
    {P // Good t ends S P} ≃
      ({e // e ∈ S} → Bool) × {Q : Equiv.Perm {x // x ∉ D t ends S} // Function.Involutive Q} where
  toFun P := (fun e => decide (P.1 (pr t e.1) = A t ends e.1),
    ⟨restr t ends P.1 P.2, fun y => Subtype.ext (P.2.1 y.1)⟩)
  invFun x := ⟨_, good_psi t ends hM hne (cc S x.1) x.2.1 x.2.2⟩
  left_inv P := by
    obtain ⟨P, hG⟩ := P
    apply Subtype.ext
    apply Equiv.ext
    intro x
    show ff t ends S _ _ x = P x
    by_cases hx : x ∈ D t ends S
    · rw [ff_in t ends _ _ hx]
      have hcc : ∀ e ∈ S, cc S (fun e : {e // e ∈ S} => decide (P (pr t e.1) = A t ends e.1)) e =
          decide (P (pr t e) = A t ends e) := fun e he => by simp [cc, he]
      have hAB := A_ne_B t ends hne
      have hM' := good_matching t ends S P hG
      have hx' := hx
      rw [mem_D] at hx'
      rcases hx' with ((⟨e, rfl⟩ | ⟨e, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
      · rw [sig_pr]
        by_cases he : e ∈ S
        · rw [if_pos he, hcc e he]
          rcases (hG.2 e).2 he with ⟨h1, -⟩ | ⟨h1, -⟩
          · simp [h1]
          · simp [h1, (hAB e).symm]
        · rw [if_neg he, (hG.2 e).1 he]
      · rw [sig_pr']
        by_cases he : e ∈ S
        · rw [if_pos he, hcc e he]
          rcases (hG.2 e).2 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2, (hAB e).symm]
        · rw [if_neg he]
          have h := (hG.2 e).1 he
          rw [← h, hG.1]
      · rw [sig_A t ends hM' _ he, hcc e he]
        rcases (hG.2 e).2 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, if_pos (by simp), ← h1, hG.1]
        · rw [h1, if_neg (by simp [(hAB e).symm]), ← h2, hG.1]
      · rw [sig_B t ends hM' hne _ he, hcc e he]
        rcases (hG.2 e).2 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, if_pos (by simp), ← h2, hG.1]
        · rw [h1, if_neg (by simp [(hAB e).symm]), ← h1, hG.1]
    · rw [ff_out t ends _ _ hx]
      rfl
  right_inv x := by
    obtain ⟨c, Q, hQ⟩ := x
    refine Prod.ext ?_ (Subtype.ext (Equiv.ext fun y => Subtype.ext ?_))
    · funext e
      show decide (ff t ends S (cc S c) Q (pr t e.1) = A t ends e.1) = c e
      rw [ff_in t ends _ _ (pr_mem t ends e.1), sig_pr, if_pos e.2]
      have : cc S c e.1 = c e := by simp [cc, e.2]
      rw [this]
      cases c e
      · simp [(A_ne_B t ends hne e.1).symm]
      · simp
    · show ff t ends S (cc S c) Q y.1 = (Q y).1
      rw [ff_out t ends _ _ y.2]

lemma invCard_congr {α β : Type} (e : α ≃ β) :
    Nat.card {P : Equiv.Perm α // Function.Involutive P} =
      Nat.card {P : Equiv.Perm β // Function.Involutive P} := by
  apply Nat.card_congr
  refine (e.permCongr).subtypeEquiv (fun P => ?_)
  constructor
  · intro h x
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, h, Equiv.apply_symm_apply]
  · intro h x
    have := h (e x)
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      at this
    exact e.injective this

lemma card_D (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) :
    (D t ends S).card = 2 * m + 2 * S.card := by
  have d1 : Disjoint (Finset.univ.image (pr (v := v) (m := m) t)) (Finset.univ.image (pr' t)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨e, rfl⟩ := h1; obtain ⟨g, h⟩ := h2; exact pr_ne_pr' t e g h.symm
  have d2 : Disjoint (S.image (A t ends)) (S.image (B t ends)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨e, he, rfl⟩ := h1; obtain ⟨g, hg, h⟩ := h2; exact A_ne_B' t ends hM hne e he g hg h.symm
  have d3 : Disjoint (Finset.univ.image (pr (v := v) (m := m) t) ∪ Finset.univ.image (pr' t))
      (S.image (A t ends) ∪ S.image (B t ends)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases h2 with ⟨g, -, h⟩ | ⟨g, -, h⟩
    · exact pr_ne_A t ends e g h.symm
    · exact pr_ne_B t ends e g h.symm
    · exact pr'_ne_A t ends e g h.symm
    · exact pr'_ne_B t ends e g h.symm
  rw [D, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d1,
    Finset.card_union_of_disjoint d2, Finset.card_image_of_injective _ (pr_inj t),
    Finset.card_image_of_injective _ (pr'_inj t),
    Finset.card_image_of_injOn (fun e he g hg h => A_injOn t ends hM e he g hg h),
    Finset.card_image_of_injOn (fun e he g hg h => B_injOn t ends hM e he g hg h)]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

lemma card_good (hM : isMatch ends S) (hne : ∀ e, (ends e).1 ≠ (ends e).2) :
    Nat.card {P // Good t ends S P} =
      2 ^ S.card * Nat.card {P : Equiv.Perm (Fin (v + t - 2 * S.card)) // Function.Involutive P} := by
  rw [Nat.card_congr (equivGood t ends hM hne), Nat.card_prod]
  congr 1
  · simp [Nat.card_eq_fintype_card]
  · apply invCard_congr
    apply Fintype.equivFinOfCardEq
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_D t ends hM hne, Fintype.card_fin]
    omega

end

lemma card_fiber {α β : Type} [Finite α] [Fintype β] (p : α → Prop) (f : α → β) :
    Nat.card {a // p a} = ∑ b, Nat.card {a // p a ∧ f a = b} := by
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  exact { toFun := fun a => ⟨f a.1, a.1, a.2, rfl⟩
          invFun := fun x => ⟨x.2.1, x.2.2.1⟩
          left_inv := fun a => rfl
          right_inv := by rintro ⟨b, a, hp, rfl⟩; rfl }

end PEqualNP.Outside.L_lib_913

open PEqualNP.Outside.L_lib_913

theorem PEqualNP.Outside.L_lib_913 : (∀ (v m : Nat) (ends : Fin m → Fin v × Fin v), (∀ e, (ends e).1 ≠ (ends e).2) →
  let vertices := fun e : Fin m => ({(ends e).1,(ends e).2} : Finset (Fin v))
  let matching := fun S : Finset (Fin m) => ∀ e ∈ S, ∀ g ∈ S, e ≠ g → Disjoint (vertices e) (vertices g)
  let tests := Finset.univ.image (fun z : Fin m × Bool =>
    ({v+2*z.1.val,v+2*z.1.val+1,if z.2 then (ends z.1).2.val else (ends z.1).1.val} : Finset Nat))
  let I := fun k : Nat => Nat.card {P : Equiv.Perm (Fin k) // Function.Involutive P}
  tests.card = 2*m ∧ (∀ R ∈ tests, R.card = 3 ∧
    (tests.filter (fun T => T ≠ R ∧ (T ∩ R).card = 2)).card = 1) ∧
  ∀ t : Nat,
    let k := v+2*m+t
    let wins := fun P : Equiv.Perm (Fin k) => Function.Involutive P ∧
      ∀ R ∈ tests, ∃ u : Fin k, u.val ∈ R ∧ (P u).val ∈ R ∧ P u ≠ u
    let active := fun P : Equiv.Perm (Fin k) => Finset.univ.filter (fun e : Fin m =>
      ¬ ∃ u : Fin k, u.val = v+2*e.val ∧ (P u).val = v+2*e.val+1)
    (∀ S : Finset (Fin m), Nat.card {P : Equiv.Perm (Fin k) // wins P ∧ active P = S} =
      if matching S then 2^S.card * I (v+t-2*S.card) else 0) ∧
    0 < Nat.card {P : Equiv.Perm (Fin k) // wins P} ∧
    Nat.card {P : Equiv.Perm (Fin k) // wins P} =
      (Finset.univ.filter matching).sum (fun S => 2^S.card * I (v+t-2*S.card))) := by
  intro v m ends hne vertices matching tests I
  have hT : tests = tsts ends := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, tsts, Finset.card_image_of_injective _ (tri_inj ends hne)]
    simp [Finset.card_univ, mul_comm]
  · intro R hR
    rw [hT] at hR ⊢
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨card_tri ends z, by rw [twin_filter ends hne z, Finset.card_singleton]⟩
  · intro t k wins active
    have hcount : ∀ S : Finset (Fin m), Nat.card {P : Equiv.Perm (Fin k) // wins P ∧ active P = S} =
        if matching S then 2 ^ S.card * I (v + t - 2 * S.card) else 0 := by
      intro S
      have e1 : Nat.card {P : Equiv.Perm (Fin k) // wins P ∧ active P = S} =
          Nat.card {P // Good t ends S P} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun P => wins_iff t ends hne S P))
      rw [e1]
      split_ifs with hM
      · exact card_good t ends hM hne
      · rw [Nat.card_eq_zero]
        left
        constructor
        rintro ⟨P, hP⟩
        exact hM (good_matching t ends S P hP)
    have htot : Nat.card {P : Equiv.Perm (Fin k) // wins P} =
        (Finset.univ.filter matching).sum (fun S => 2 ^ S.card * I (v + t - 2 * S.card)) := by
      rw [card_fiber wins active, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      rw [hcount S]
    refine ⟨hcount, ?_, htot⟩
    rw [htot]
    refine Finset.sum_pos' (fun S _ => Nat.zero_le _) ⟨∅, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e he => absurd he (Finset.notMem_empty e)⟩
    · haveI : ∀ n : ℕ, Nonempty {P : Equiv.Perm (Fin n) // Function.Involutive P} :=
        fun n => ⟨⟨1, fun _ => rfl⟩⟩
      exact Nat.mul_pos (by positivity) Nat.card_pos
