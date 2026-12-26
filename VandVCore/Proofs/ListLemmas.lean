module

public import VandVCore.Obligations

namespace VandVCore.Proofs

@[expose] public section

open VandVCore
open VandVCore.Obligations

theorem allExcept_ok_iff {ε α : Type} (f : α → Except ε Unit) :
    ∀ (xs : List α), allExcept f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [allExcept]
  | x :: rest => by
    unfold allExcept
    cases hfx : f x with
    | error err =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have := hall x List.mem_cons_self
      rw [hfx] at this
      cases this
    | ok u =>
      cases u
      simp only [allExcept_ok_iff f rest, List.forall_mem_cons, hfx, true_and]

theorem allExcept_ok_of_forall {ε α : Type} {f : α → Except ε Unit} {xs : List α}
    (h : ∀ x ∈ xs, f x = .ok ()) : allExcept f xs = .ok () :=
  (allExcept_ok_iff f xs).mpr h

theorem forall_of_allExcept_ok {ε α : Type} {f : α → Except ε Unit} {xs : List α}
    (h : allExcept f xs = .ok ()) : ∀ x ∈ xs, f x = .ok () :=
  (allExcept_ok_iff f xs).mp h

theorem list_contains_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    xs.contains a = true ↔ a ∈ xs := by
  simp [List.contains_eq_mem]

theorem list_contains_eq_false_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    xs.contains a = false ↔ a ∉ xs := by
  simp [List.contains_eq_mem]

theorem nel_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] (xs : NonEmptyList α) (a : α) :
    xs.contains a = true ↔ a ∈ xs.toList := by
  unfold NonEmptyList.contains NonEmptyList.toList
  simp only [Bool.or_eq_true, beq_iff_eq, list_contains_eq_true_iff, List.mem_cons]
  exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

theorem nel_all_iff {α : Type} (p : α → Bool) (xs : NonEmptyList α) :
    xs.all p = true ↔ ∀ a ∈ xs.toList, p a = true := by
  unfold NonEmptyList.all NonEmptyList.toList
  simp only [Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons]

theorem nel_any_iff {α : Type} (p : α → Bool) (xs : NonEmptyList α) :
    xs.any p = true ↔ ∃ a ∈ xs.toList, p a = true := by
  unfold NonEmptyList.any NonEmptyList.toList
  simp only [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨x, hx, hpx⟩)
    · exact ⟨xs.head, List.mem_cons_self, h⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩
  · rintro ⟨a, ha, hpa⟩
    rcases List.mem_cons.mp ha with rfl | htl
    · exact .inl hpa
    · exact .inr ⟨a, htl, hpa⟩

theorem nel_mem_appendList {α : Type} (xs : NonEmptyList α) (ys : List α) (a : α) :
    a ∈ (xs.appendList ys).toList ↔ a ∈ xs.toList ∨ a ∈ ys := by
  unfold NonEmptyList.appendList NonEmptyList.toList
  simp only [List.mem_cons, List.mem_append, or_assoc]

theorem nel_length_eq_toList_length {α : Type} (xs : NonEmptyList α) :
    xs.length = xs.toList.length := by
  unfold NonEmptyList.length NonEmptyList.toList
  simp [Nat.add_comm]

theorem nel_ofList?_eq_some_iff {α : Type} {xs : List α} {nel : NonEmptyList α} :
    NonEmptyList.ofList? xs = some nel ↔ xs = nel.toList := by
  cases xs with
  | nil => simp [NonEmptyList.ofList?, NonEmptyList.toList]
  | cons h t =>
    simp only [NonEmptyList.ofList?, Option.some.injEq, NonEmptyList.toList]
    constructor
    · intro hEq; subst hEq; rfl
    · intro hEq
      cases nel
      simp only [List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      rfl

theorem nel_ofList?_eq_none_iff {α : Type} {xs : List α} :
    NonEmptyList.ofList? xs = none ↔ xs = [] := by
  cases xs <;> simp [NonEmptyList.ofList?]

private theorem eraseDupsBy_loop_mem_iff {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (ys acc : List α),
      a ∈ List.eraseDupsBy.loop (· == ·) ys acc ↔ a ∈ ys ∨ a ∈ acc
  | [], acc => by simp [List.eraseDupsBy.loop]
  | y :: rest, acc => by
    unfold List.eraseDupsBy.loop
    split
    · rename_i hEx
      rw [eraseDupsBy_loop_mem_iff a rest acc]
      simp only [List.mem_cons]
      constructor
      · rintro (hr | ha)
        · exact .inl (.inr hr)
        · exact .inr ha
      · rintro ((rfl | hr) | ha)
        · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hEx
          exact .inr (beq_iff_eq.mp hba ▸ hb)
        · exact .inl hr
        · exact .inr ha
    · rw [eraseDupsBy_loop_mem_iff a rest (y :: acc)]
      simp only [List.mem_cons]
      constructor
      · rintro (hr | rfl | ha)
        · exact .inl (.inr hr)
        · exact .inl (.inl rfl)
        · exact .inr ha
      · rintro ((rfl | hr) | ha)
        · exact .inr (.inl rfl)
        · exact .inl hr
        · exact .inr (.inr ha)

theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    a ∈ xs.eraseDups ↔ a ∈ xs := by
  simpa [List.eraseDups, List.eraseDupsBy] using eraseDupsBy_loop_mem_iff a xs []

private theorem eraseDupsBy_loop_length_le {α : Type} [BEq α] :
    ∀ (ys acc : List α),
      (List.eraseDupsBy.loop (· == ·) ys acc).length ≤ ys.length + acc.length
  | [], acc => by simp [List.eraseDupsBy.loop]
  | y :: rest, acc => by
    unfold List.eraseDupsBy.loop
    split
    · have h := eraseDupsBy_loop_length_le rest acc
      simp only [List.length_cons]
      omega
    · have h := eraseDupsBy_loop_length_le rest (y :: acc)
      simp only [List.length_cons] at h ⊢
      omega

theorem eraseDups_length_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  simpa [List.eraseDups, List.eraseDupsBy] using eraseDupsBy_loop_length_le xs []

theorem eraseDups_eq_self_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (h : xs.Nodup) :
    xs.eraseDups = xs := by
  have hgo : ∀ (ys acc : List α), ys.Nodup → (∀ y ∈ ys, ∀ b ∈ acc, y ≠ b) →
      List.eraseDupsBy.loop (· == ·) ys acc = acc.reverse ++ ys := by
    intro ys
    induction ys with
    | nil => intro acc _ _; simp [List.eraseDupsBy.loop]
    | cons y rest ih =>
      intro acc hnd hdisj
      rw [List.nodup_cons] at hnd
      have hnot : (acc.any (fun b => y == b)) = false := by
        cases hAny : acc.any (fun b => y == b) with
        | false => rfl
        | true =>
          obtain ⟨b, hb, hby⟩ := List.any_eq_true.mp hAny
          exact absurd (beq_iff_eq.mp hby) (hdisj y List.mem_cons_self b hb)
      unfold List.eraseDupsBy.loop
      simp only [hnot]
      rw [ih (y :: acc) hnd.2]
      · simp [List.reverse_cons, List.append_assoc]
      · intro z hz b hb
        rcases List.mem_cons.mp hb with rfl | hbAcc
        · intro heq; subst heq; exact hnd.1 hz
        · exact hdisj z (List.mem_cons_of_mem _ hz) b hbAcc
  simpa [List.eraseDups, List.eraseDupsBy] using hgo xs [] h (fun _ _ _ hb => nomatch hb)

theorem nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    intro heq
    subst heq
    exact h.1 (List.mem_reverse.mp ha)

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  have hgo : ∀ (ys acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) ys acc).Nodup := by
    intro ys
    induction ys with
    | nil => intro acc hnd; simpa [List.eraseDupsBy.loop] using nodup_reverse hnd
    | cons y rest ih =>
      intro acc hnd
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc hnd
      · rename_i hnot
        apply ih (y :: acc)
        rw [List.nodup_cons]
        refine ⟨fun hy => ?_, hnd⟩
        have htrue : (acc.any fun x2 => y == x2) = true :=
          List.any_eq_true.mpr ⟨y, hy, beq_self_eq_true y⟩
        rw [htrue] at hnot
        cases hnot
  exact hgo xs [] List.nodup_nil

theorem eraseDups_length_eq_iff_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.length = xs.length ↔ xs.Nodup := by
  constructor
  · intro hlen
    have hgo : ∀ (ys acc : List α), acc.Nodup →
        (List.eraseDupsBy.loop (· == ·) ys acc).length = ys.length + acc.length →
        ys.Nodup ∧ ∀ y ∈ ys, y ∉ acc := by
      intro ys
      induction ys with
      | nil => intro acc _ _; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      | cons y rest ih =>
        intro acc hnd hEq
        unfold List.eraseDupsBy.loop at hEq
        split at hEq
        · have hle := eraseDupsBy_loop_length_le rest acc
          simp only [List.length_cons] at hEq
          omega
        · rename_i hnot
          have hya : y ∉ acc := fun hy => by
            have htrue : (acc.any fun x2 => y == x2) = true :=
              List.any_eq_true.mpr ⟨y, hy, beq_self_eq_true y⟩
            rw [htrue] at hnot
            cases hnot
          have hEq' : (List.eraseDupsBy.loop (· == ·) rest (y :: acc)).length = rest.length + (y :: acc).length := by
            simp only [List.length_cons] at hEq ⊢; omega
          obtain ⟨hrestNd, hrestNot⟩ := ih (y :: acc) (List.nodup_cons.mpr ⟨hya, hnd⟩) hEq'
          refine ⟨List.nodup_cons.mpr ⟨fun hyr => hrestNot y hyr List.mem_cons_self, hrestNd⟩, ?_⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzRest
          · exact hya
          · exact fun hza => hrestNot z hzRest (List.mem_cons_of_mem _ hza)
    exact (hgo xs [] List.nodup_nil (by simpa [List.eraseDups, List.eraseDupsBy] using hlen)).1
  · intro hnd
    rw [eraseDups_eq_self_of_nodup hnd]

private theorem eraseDupsBy_loop_sublist {α : Type} [BEq α] :
    ∀ (ys acc : List α),
      (List.eraseDupsBy.loop (· == ·) ys acc).Sublist (acc.reverse ++ ys)
  | [], acc => by simp [List.eraseDupsBy.loop]
  | y :: rest, acc => by
    unfold List.eraseDupsBy.loop
    split
    · have h := eraseDupsBy_loop_sublist rest acc
      exact h.trans (List.Sublist.append_left (List.sublist_cons_self y rest) acc.reverse)
    · have h := eraseDupsBy_loop_sublist rest (y :: acc)
      simpa [List.reverse_cons, List.append_assoc] using h

theorem eraseDups_sublist {α : Type} [BEq α] (xs : List α) : xs.eraseDups.Sublist xs := by
  simpa [List.eraseDups, List.eraseDupsBy] using eraseDupsBy_loop_sublist xs []

theorem mem_eq_of_map_nodup {α β : Type} {f : α → β} {xs : List α} {a b : α}
    (hnd : (xs.map f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hfeq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hfeq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hfeq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

theorem find?_eq_some_of_mem_nodup {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {xs : List α}
    {a : α} (hnd : (xs.map f).Nodup) (ha : a ∈ xs) :
    xs.find? (fun x => f x == f a) = some a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp [List.find?]
    · have hne : f x ≠ f a := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem ha')
      have hbeq : (f x == f a) = false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih hnd.2 ha'

theorem mem_of_find?_eq_some {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem mem_upsertBranchRun_replace_iff {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hnd : (runs.map (·.branch.branch)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch) (x : BranchRunState) :
    x ∈ upsertBranchRun runs br' ↔ x = br' ∨ (x ∈ runs ∧ x ≠ br) := by
  unfold upsertBranchRun
  have hany : runs.any (fun y => y.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨br, hbr, beq_iff_eq.mpr hbb.symm⟩
  simp only [hany, ↓reduceIte, List.mem_map]
  constructor
  · rintro ⟨y, hy, hEq⟩
    by_cases hyb : y.branch.branch = br'.branch.branch
    · simp only [hyb, beq_self_eq_true, ↓reduceIte] at hEq
      exact .inl hEq.symm
    · have hne : y ≠ br := fun heq => hyb (by rw [heq, hbb])
      have hbf : (y.branch.branch == br'.branch.branch) = false := beq_false_of_ne hyb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hEq
      subst hEq
      exact .inr ⟨hy, hne⟩
  · rintro (rfl | ⟨hx, hne⟩)
    · exact ⟨br, hbr, by simp [hbb]⟩
    · have hneb : x.branch.branch ≠ br'.branch.branch := fun heq =>
        hne (mem_eq_of_map_nodup hnd hx hbr (heq.trans hbb))
      exact ⟨x, hx, by simp [beq_false_of_ne hneb]⟩

theorem mem_upsertBranchRun_append_iff {runs : List BranchRunState} {br' : BranchRunState}
    (hfresh : ∀ b ∈ runs, b.branch.branch ≠ br'.branch.branch) (x : BranchRunState) :
    x ∈ upsertBranchRun runs br' ↔ x ∈ runs ∨ x = br' := by
  unfold upsertBranchRun
  have hany : runs.any (fun y => y.branch.branch == br'.branch.branch) = false := by
    cases h : runs.any (fun y => y.branch.branch == br'.branch.branch) with
    | false => rfl
    | true =>
      obtain ⟨b, hb, hbeq⟩ := List.any_eq_true.mp h
      exact absurd (beq_iff_eq.mp hbeq) (hfresh b hb)
  simp [hany]

theorem upsertBranchRun_map_branch_replace {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbb : br'.branch.branch = br.branch.branch) :
    (upsertBranchRun runs br').map (·.branch.branch) = runs.map (·.branch.branch) := by
  unfold upsertBranchRun
  have hany : runs.any (fun y => y.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨br, hbr, beq_iff_eq.mpr hbb.symm⟩
  simp only [hany, ↓reduceIte, List.map_map]
  apply List.map_congr_left
  intro y _
  dsimp only [Function.comp_apply]
  split
  · rename_i hEq
    exact (beq_iff_eq.mp hEq).symm
  · rfl

theorem upsertBranchRun_runIds_nodup_replace {runs : List BranchRunState} {br br' : BranchRunState}
    (hbr : br ∈ runs) (hbn : (runs.map (·.branch.branch)).Nodup)
    (hrn : (runs.map (·.runId)).Nodup)
    (hbb : br'.branch.branch = br.branch.branch) (hrid : br'.runId = br.runId) :
    ((upsertBranchRun runs br').map (·.runId)).Nodup := by
  unfold upsertBranchRun
  have hany : runs.any (fun y => y.branch.branch == br'.branch.branch) = true :=
    List.any_eq_true.mpr ⟨br, hbr, beq_iff_eq.mpr hbb.symm⟩
  simp only [hany, ↓reduceIte, List.map_map]
  have heq : runs.map ((·.runId) ∘ fun x => if x.branch.branch == br'.branch.branch then br' else x) =
      runs.map (·.runId) := by
    apply List.map_congr_left
    intro y hy
    dsimp only [Function.comp_apply]
    by_cases hyb : y.branch.branch = br'.branch.branch
    · have hyEq : y = br := mem_eq_of_map_nodup hbn hy hbr (hyb.trans hbb)
      subst hyEq
      simp [hbb, hrid]
    · simp [beq_false_of_ne hyb]
  rw [heq]
  exact hrn

theorem mem_upsertSM1_iff {sm1s : List SM1Record} {rec : SM1Record} (x : SM1Record) :
    x ∈ upsertSM1 sm1s rec → x = rec ∨ (x ∈ sm1s ∧ x.source ≠ rec.source) := by
  unfold upsertSM1
  split
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hys : y.source = rec.source
    · simp [hys]
    · simp only [beq_false_of_ne hys, Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨hy, hys⟩
  · rename_i hnot
    intro hx
    rcases List.mem_append.mp hx with hxOld | hxNew
    · have hne : x.source ≠ rec.source := fun heq =>
        hnot (List.any_eq_true.mpr ⟨x, hxOld, beq_iff_eq.mpr heq⟩)
      exact .inr ⟨hxOld, hne⟩
    · exact .inl (List.mem_singleton.mp hxNew)

theorem self_mem_upsertSM1 (sm1s : List SM1Record) (rec : SM1Record) :
    rec ∈ upsertSM1 sm1s rec := by
  unfold upsertSM1
  split
  · rename_i hany
    obtain ⟨y, hy, hys⟩ := List.any_eq_true.mp hany
    exact List.mem_map.mpr ⟨y, hy, by simp [hys]⟩
  · exact List.mem_append_right _ List.mem_cons_self

theorem upsertSM1_sources_nodup {sm1s : List SM1Record} {rec : SM1Record}
    (hnd : (sm1s.map (·.source)).Nodup) :
    ((upsertSM1 sm1s rec).map (·.source)).Nodup := by
  unfold upsertSM1
  split
  · rw [List.map_map]
    have heq : sm1s.map ((·.source) ∘ fun r => if r.source == rec.source then rec else r) =
        sm1s.map (·.source) := by
      apply List.map_congr_left
      intro y _
      dsimp only [Function.comp_apply]
      by_cases hys : y.source = rec.source
      · simp [hys]
      · simp [beq_false_of_ne hys]
    rw [heq]
    exact hnd
  · rename_i hnot
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun s hs s2 hs2 => ?_⟩
    rw [List.mem_singleton.mp hs2]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    intro heq
    exact hnot (List.any_eq_true.mpr ⟨y, hy, beq_iff_eq.mpr heq⟩)

theorem upsertSM1_any_source_mono {sm1s : List SM1Record} {rec : SM1Record} {src : DefectSource}
    (h : sm1s.any (fun r => r.source == src) = true) :
    (upsertSM1 sm1s rec).any (fun r => r.source == src) = true := by
  obtain ⟨r, hr, hrs⟩ := List.any_eq_true.mp h
  have hsrc : r.source = src := beq_iff_eq.mp hrs
  by_cases hrr : r.source = rec.source
  · exact List.any_eq_true.mpr ⟨rec, self_mem_upsertSM1 sm1s rec, beq_iff_eq.mpr (hrr.symm.trans hsrc)⟩
  · unfold upsertSM1
    split
    · exact List.any_eq_true.mpr ⟨r, List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hrr]⟩, hrs⟩
    · exact List.any_eq_true.mpr ⟨r, List.mem_append_left _ hr, hrs⟩

theorem upsertSM1_preserves_other {sm1s : List SM1Record} {rec r : SM1Record}
    (hr : r ∈ sm1s) (hne : r.source ≠ rec.source) :
    r ∈ upsertSM1 sm1s rec := by
  unfold upsertSM1
  split
  · exact List.mem_map.mpr ⟨r, hr, by simp [beq_false_of_ne hne]⟩
  · exact List.mem_append_left _ hr

theorem validateSnapshotAuthority_ok_iff
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors : List ActorId)
    (forElim : Bool)
    (ctx : String) :
    validateSnapshotAuthority ownership rec requireOwner authors forElim ctx = .ok () ↔
    rec.repo = ownership.repo ∧
    ((rec.principal = .humanOwner ∧ rec.origin = .explicitInteractive ∧
        rec.wasOwnerAuthority = true ∧ ownership.hasOwner rec.actor = true ∧
        (forElim = true → rec.actor ∉ authors)) ∨
     (rec.principal = .authorizedOwnerCoordinator ∧ rec.origin = .explicitInteractive ∧
        rec.wasOwnerAuthority = true ∧ ownership.hasOwner rec.actor = true ∧
        ownership.humanOnlyGovernance = false ∧ rec.actor ∉ authors) ∨
     (rec.principal = .independentChecker ∧ rec.wasOwnerAuthority = false ∧
        requireOwner = false ∧ rec.actor ∉ authors)) := by
  unfold validateSnapshotAuthority
  by_cases hr : rec.repo = ownership.repo
  · simp only [hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hp : rec.principal <;> cases ho : rec.origin <;> cases hw : rec.wasOwnerAuthority <;>
      simp only [reduceCtorEq, false_and, true_and, false_or, or_false]
    · cases hown : ownership.hasOwner rec.actor
      · simp
      · cases forElim
        · simp
        · by_cases hmem : rec.actor ∈ authors <;> simp [hmem]
    · cases hown : ownership.hasOwner rec.actor
      · simp
      · cases hhg : ownership.humanOnlyGovernance
        · by_cases hmem : rec.actor ∈ authors <;> simp [hmem]
        · simp
    · cases requireOwner
      · by_cases hmem : rec.actor ∈ authors <;> simp [hmem]
      · simp
    · cases requireOwner
      · by_cases hmem : rec.actor ∈ authors <;> simp [hmem]
      · simp
  · simp [bne_iff_ne, hr]

theorem validatePersisted_iff_snapshot
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors : List ActorId)
    (forElim : Bool)
    (ctx : String) :
    validatePersistedAuthorityRecord ownership rec requireOwner authors forElim = .ok () ↔
    validateSnapshotAuthority ownership rec requireOwner authors forElim ctx = .ok () := by
  unfold validatePersistedAuthorityRecord validateSnapshotAuthority
  by_cases hr : rec.repo != ownership.repo
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    cases rec.principal <;> cases rec.origin <;> cases rec.wasOwnerAuthority <;>
      cases ownership.hasOwner rec.actor <;> cases ownership.humanOnlyGovernance <;>
      cases requireOwner <;> cases forElim <;> cases authors.contains rec.actor <;> simp

theorem validateSnapshotAuthority_subset
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors1 authors2 : List ActorId)
    (forElim : Bool)
    (ctx : String)
    (hsub : ∀ a, a ∈ authors2 → a ∈ authors1)
    (hok : validateSnapshotAuthority ownership rec requireOwner authors1 forElim ctx = .ok ()) :
    validateSnapshotAuthority ownership rec requireOwner authors2 forElim ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2, h3, h4, fun hf hmem => h5 hf (hsub _ hmem)⟩
  · exact .inr (.inl ⟨h1, h2, h3, h4, h5, fun hmem => h6 (hsub _ hmem)⟩)
  · exact .inr (.inr ⟨h1, h2, h3, fun hmem => h4 (hsub _ hmem)⟩)

theorem validateSnapshotAuthority_requireOwner_mono
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (authors : List ActorId)
    (forElim : Bool)
    (ctx : String)
    (hok : validateSnapshotAuthority ownership rec true authors forElim ctx = .ok ()) :
    validateSnapshotAuthority ownership rec false authors forElim ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with h | h | ⟨_, _, hreq, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · cases hreq

theorem validateSnapshotAuthority_of_explicitOwner
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (authors : List ActorId)
    (forElim : Bool)
    (ctx : String)
    (hown : rec.wasOwnerAuthority = true)
    (hok : validateSnapshotAuthority ownership rec false authors forElim ctx = .ok ()) :
    validateSnapshotAuthority ownership rec true authors forElim ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with h | h | ⟨_, hwa, _, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rw [hown] at hwa; cases hwa

theorem validateSnapshotAuthority_forElim_mono
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors : List ActorId)
    (ctx : String)
    (hok : validateSnapshotAuthority ownership rec requireOwner authors true ctx = .ok ()) :
    validateSnapshotAuthority ownership rec requireOwner authors false ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with ⟨h1, h2, h3, h4, _⟩ | h | h
  · exact .inl ⟨h1, h2, h3, h4, fun hf => by cases hf⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem validateSnapshotAuthority_ctx_irrel
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors : List ActorId)
    (forElim : Bool)
    (ctx1 ctx2 : String)
    (hok : validateSnapshotAuthority ownership rec requireOwner authors forElim ctx1 = .ok ()) :
    validateSnapshotAuthority ownership rec requireOwner authors forElim ctx2 = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  exact hok

theorem validateSnapshotAuthority_extend_by_compat
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authors extra : List ActorId)
    (forElim : Bool)
    (ctx : String)
    (hok : validateSnapshotAuthority ownership rec requireOwner authors forElim ctx = .ok ())
    (hcompat : ∀ a ∈ extra, authorityConflictsWithAuthor rec forElim a = false) :
    validateSnapshotAuthority ownership rec requireOwner (authors ++ extra) forElim ctx = .ok () := by
  rw [validateSnapshotAuthority_ok_iff] at hok ⊢
  refine ⟨hok.1, ?_⟩
  rcases hok.2 with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · refine .inl ⟨h1, h2, h3, h4, fun hf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hOld | hNew
    · exact h5 hf hOld
    · have hc := hcompat rec.actor hNew
      simp [authorityConflictsWithAuthor, h1, hf] at hc
  · refine .inr (.inl ⟨h1, h2, h3, h4, h5, fun hmem => ?_⟩)
    rcases List.mem_append.mp hmem with hOld | hNew
    · exact h6 hOld
    · have hc := hcompat rec.actor hNew
      simp [authorityConflictsWithAuthor, h1] at hc
  · refine .inr (.inr ⟨h1, h2, h3, fun hmem => ?_⟩)
    rcases List.mem_append.mp hmem with hOld | hNew
    · exact h4 hOld
    · have hc := hcompat rec.actor hNew
      simp [authorityConflictsWithAuthor, h1] at hc

theorem checkCertifierAgainstActors_ok_iff
    (cand : List ActorId) (rec : PersistedAuthorityRecord) (forElim : Bool) :
    checkCertifierAgainstActors cand rec forElim = .ok () ↔
    ∀ a ∈ cand, authorityConflictsWithAuthor rec forElim a = false := by
  unfold checkCertifierAgainstActors
  rw [allExcept_ok_iff]
  constructor
  · intro h a ha
    have ha' := h a ha
    cases hc : authorityConflictsWithAuthor rec forElim a with
    | false => rfl
    | true => simp [hc] at ha'
  · intro h a ha
    simp [h a ha]

theorem mem_lookupLedgerAuthors_iff
    (ledger : RepoLedger) (occ : OccurrenceKey) (extra : List ChangeRecord) (a : ActorId) :
    a ∈ lookupLedgerAuthors ledger occ extra ↔
    (∃ p ∈ ledger.changeAuthors, occ.contains p.1 = true ∧ a ∈ p.2.toList) ∨
    (∃ c ∈ extra, occ.contains c.changeId = true ∧ a ∈ c.authorsAndFixers.toList) := by
  unfold lookupLedgerAuthors
  rw [mem_eraseDups_iff]
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, and_assoc]

theorem checkStep_mem_allCore (st : CheckStep) : st ∈ CheckStep.allCore := by
  cases st <;> decide

theorem mem_normalizeCheckSteps_iff (xs : List CheckStep) (st : CheckStep) :
    st ∈ normalizeCheckSteps xs ↔ st ∈ xs := by
  unfold normalizeCheckSteps
  simp [List.mem_filter, checkStep_mem_allCore]

theorem normalizeCheckSteps_contains_iff (xs : List CheckStep) (st : CheckStep) :
    (normalizeCheckSteps xs).contains st = true ↔ xs.contains st = true := by
  simp only [list_contains_eq_true_iff, mem_normalizeCheckSteps_iff]

theorem removeCheckStep_mem_iff (xs : List CheckStep) (cleared st : CheckStep) :
    st ∈ removeCheckStep xs cleared ↔ st ∈ xs ∧ st ≠ cleared := by
  unfold removeCheckStep
  simp only [List.mem_filter, bne_iff_ne, ne_eq]

theorem removeCheckStep_contains_self_false (xs : List CheckStep) (cleared : CheckStep) :
    (removeCheckStep xs cleared).contains cleared = false := by
  rw [list_contains_eq_false_iff, removeCheckStep_mem_iff]
  intro h
  exact h.2 rfl

theorem normalizeCheckSteps_pairwise (xs : List CheckStep) :
    (normalizeCheckSteps xs).Pairwise (fun a b => a.rank ≤ b.rank) := by
  unfold normalizeCheckSteps
  exact List.Pairwise.filter _ (by decide : CheckStep.allCore.Pairwise (fun a b => a.rank ≤ b.rank))

theorem nextSweepStep?_eq_some_lint_no_verify (xs : List CheckStep)
    (h : nextSweepStep? xs = some .lint) :
    xs.contains .verify = false := by
  unfold nextSweepStep? at h
  cases hnorm : normalizeCheckSteps xs with
  | nil => simp [hnorm] at h
  | cons hd tl =>
    simp only [hnorm, List.head?_cons, Option.some.injEq] at h
    subst h
    rw [list_contains_eq_false_iff, ← mem_normalizeCheckSteps_iff, hnorm]
    intro hmem
    rcases List.mem_cons.mp hmem with hEq | hInTl
    · cases hEq
    · have hpw := normalizeCheckSteps_pairwise xs
      rw [hnorm, List.pairwise_cons] at hpw
      have hle := hpw.1 .verify hInTl
      simp [CheckStep.rank] at hle

theorem nextSweepStep?_mem (xs : List CheckStep) (st : CheckStep)
    (h : nextSweepStep? xs = some st) : st ∈ xs := by
  unfold nextSweepStep? at h
  cases hnorm : normalizeCheckSteps xs with
  | nil => simp [hnorm] at h
  | cons hd tl =>
    simp only [hnorm, List.head?_cons, Option.some.injEq] at h
    subst h
    exact (mem_normalizeCheckSteps_iff xs hd).mp (by rw [hnorm]; exact List.mem_cons_self)

theorem nextSweepStep?_eq_none_iff (xs : List CheckStep) :
    nextSweepStep? xs = none ↔ xs = [] := by
  unfold nextSweepStep?
  cases hnorm : normalizeCheckSteps xs with
  | nil =>
    simp only [List.head?_nil, true_iff]
    cases xs with
    | nil => rfl
    | cons x rest =>
      have hmem : x ∈ normalizeCheckSteps (x :: rest) :=
        (mem_normalizeCheckSteps_iff (x :: rest) x).mpr List.mem_cons_self
      rw [hnorm] at hmem
      cases hmem
  | cons hd tl =>
    simp only [List.head?_cons, reduceCtorEq, false_iff]
    intro hnil
    subst hnil
    simp [normalizeCheckSteps, CheckStep.allCore] at hnorm

end

end VandVCore.Proofs
