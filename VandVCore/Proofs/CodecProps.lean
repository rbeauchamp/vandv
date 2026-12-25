module

public import VandVCore.Json
public import VandVCore.Yaml

@[expose] public section

namespace VandVCore

private theorem hexDigitVal?_hexLowerChar (n : Nat) (h : n < 16) :
    hexDigitVal? (hexLowerChar n) = some n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | n + 16 => omega

private theorem parseJsonStringChars_normal (c : Char) (tail acc : List Char) (pos : JsonPos)
    (hneQ : c ≠ '"') (hneS : c ≠ '\\') (hge : ¬ c.toNat < 0x20) :
    parseJsonStringChars (c :: tail) pos acc =
      parseJsonStringChars tail (advanceJsonChar pos c) (c :: acc) := by
  conv => lhs; unfold parseJsonStringChars
  split
  · rename_i heq
    cases heq
  · rename_i rest heq
    exact absurd (List.cons.inj heq).1 hneQ
  · rename_i rest heq
    exact absurd (List.cons.inj heq).1 hneS
  · rename_i c1 rest heq
    have ⟨hc, hrest⟩ := List.cons.inj heq
    subst hc
    subst hrest
    simp [hge]

private theorem escapeJsonChar_roundtrip (c : Char) (tail acc : List Char) (pos : JsonPos) :
    ∃ pos', parseJsonStringChars (escapeJsonChar c ++ tail) pos acc =
      parseJsonStringChars tail pos' (c :: acc) := by
  unfold escapeJsonChar
  split
  · rename_i h
    have hc : c = '"' := eq_of_beq h
    subst hc
    exact ⟨advanceJsonCols pos 2, rfl⟩
  · split
    · rename_i h
      have hc : c = '\\' := eq_of_beq h
      subst hc
      exact ⟨advanceJsonCols pos 2, rfl⟩
    · split
      · rename_i h
        have hc : c = Char.ofNat 0x08 := eq_of_beq h
        subst hc
        exact ⟨advanceJsonCols pos 2, rfl⟩
      · split
        · rename_i h
          have hc : c = Char.ofNat 0x0C := eq_of_beq h
          subst hc
          exact ⟨advanceJsonCols pos 2, rfl⟩
        · split
          · rename_i h
            have hc : c = '\n' := eq_of_beq h
            subst hc
            exact ⟨advanceJsonCols pos 2, rfl⟩
          · split
            · rename_i h
              have hc : c = '\r' := eq_of_beq h
              subst hc
              exact ⟨advanceJsonCols pos 2, rfl⟩
            · split
              · rename_i h
                have hc : c = '\t' := eq_of_beq h
                subst hc
                exact ⟨advanceJsonCols pos 2, rfl⟩
              · split
                · rename_i hlt
                  have hdiv : c.toNat / 16 < 16 := by omega
                  have hmod : c.toNat % 16 < 16 := by omega
                  have hhex :
                      parseHex4 '0' '0' (hexLowerChar (c.toNat / 16)) (hexLowerChar (c.toNat % 16)) =
                        some c.toNat := by
                    simp [parseHex4, hexDigitVal?_hexLowerChar (c.toNat / 16) hdiv,
                      hexDigitVal?_hexLowerChar (c.toNat % 16) hmod]
                    have h0 : hexDigitVal? '0' = some 0 := rfl
                    rw [h0]
                    simp
                    omega
                  refine ⟨advanceJsonCols pos 6, ?_⟩
                  simp only [List.cons_append, List.nil_append, parseJsonStringChars, hhex]
                  have hnotHigh : ¬(0xD800 ≤ c.toNat ∧ c.toNat ≤ 0xDBFF) := by omega
                  have hnotLow : ¬(0xDC00 ≤ c.toNat ∧ c.toNat ≤ 0xDFFF) := by omega
                  simp [hnotHigh, hnotLow, Char.ofNat_toNat]
                · rename_i hnotQuote hnotSlash _ _ _ _ _ hnotCtrl
                  have hcneQ : c ≠ '"' := fun heq => hnotQuote (by simp [heq])
                  have hcneS : c ≠ '\\' := fun heq => hnotSlash (by simp [heq])
                  refine ⟨advanceJsonChar pos c, ?_⟩
                  simp only [List.cons_append, List.nil_append]
                  exact parseJsonStringChars_normal c tail acc pos hcneQ hcneS hnotCtrl

private theorem parseJsonStringChars_escapeJsonChars (cs tail acc : List Char) (pos : JsonPos) :
    ∃ pos', parseJsonStringChars (escapeJsonChars cs ++ '"' :: tail) pos acc =
      .ok (String.ofList (acc.reverse ++ cs), tail, pos') := by
  induction cs generalizing acc pos with
  | nil =>
      refine ⟨advanceJsonCols pos 1, ?_⟩
      simp [escapeJsonChars, parseJsonStringChars]
  | cons c rest ih =>
      simp only [escapeJsonChars, List.append_assoc]
      obtain ⟨pos1, hstep⟩ := escapeJsonChar_roundtrip c (escapeJsonChars rest ++ '"' :: tail) acc pos
      rw [hstep]
      obtain ⟨pos2, hrest⟩ := ih (c :: acc) pos1
      refine ⟨pos2, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hrest

private def NoLeadingDigit (cs : List Char) : Prop :=
  ∀ c r, cs = c :: r → isJsonDigit c = false

private def NoNumberCont (cs : List Char) : Prop :=
  ∀ c r, cs = c :: r → isJsonDigit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

private theorem noLeadingDigit_of_noNumberCont {cs : List Char} (h : NoNumberCont cs) :
    NoLeadingDigit cs :=
  fun c r hcs => (h c r hcs).1

private theorem isJsonDigit_decDigitChar (d : Nat) (h : d < 10) :
    isJsonDigit (decDigitChar d) = true := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | d + 10 => omega

private theorem asciiDigitVal_decDigitChar (d : Nat) (h : d < 10) :
    asciiDigitVal (decDigitChar d) = d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | d + 10 => omega

private theorem decDigitChar_pos_bounds (d : Nat) (h1 : 0 < d) (h2 : d < 10) :
    ('1' ≤ decDigitChar d && decDigitChar d ≤ '9') = true := by
  match d with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | d + 10 => omega

private theorem natToDecLoop_indep :
    ∀ (f1 f2 n : Nat) (acc : List Char),
      n < f1 → n < f2 → natToDecLoop f1 n acc = natToDecLoop f2 n acc
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, n, acc, h1, h2 => by
      simp only [natToDecLoop]
      split
      · rfl
      · exact natToDecLoop_indep f1 f2 (n / 10) (decDigitChar (n % 10) :: acc) (by omega) (by omega)

private theorem natToDecLoop_eq_append :
    ∀ (fuel n : Nat) (acc : List Char),
      n < fuel → natToDecLoop fuel n acc = natToDecLoop fuel n [] ++ acc
  | 0, _, _, h => by omega
  | fuel + 1, n, acc, h => by
      simp only [natToDecLoop]
      split
      · rfl
      · have hdiv : n / 10 < fuel := by omega
        rw [natToDecLoop_eq_append fuel (n / 10) (decDigitChar (n % 10) :: acc) hdiv]
        rw [natToDecLoop_eq_append fuel (n / 10) [decDigitChar (n % 10)] hdiv]
        simp [List.append_assoc]

private theorem natToDecChars_unfold (n : Nat) :
    natToDecChars n =
      if n < 10 then
        [decDigitChar n]
      else
        natToDecChars (n / 10) ++ [decDigitChar (n % 10)] := by
  conv => lhs; unfold natToDecChars natToDecLoop
  split
  · rename_i hlt
    have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
    simp [hmod]
  · rename_i hge
    have hdiv1 : n / 10 < n := by omega
    have hdiv2 : n / 10 < n / 10 + 1 := by omega
    rw [natToDecLoop_eq_append n (n / 10) [decDigitChar (n % 10)] hdiv1]
    rw [natToDecLoop_indep n (n / 10 + 1) (n / 10) [] hdiv1 hdiv2]
    rfl

private theorem parseDecDigitsLoop_append (ds tail : List Char) (pos : JsonPos) (acc count : Nat)
    (hds : ∀ c ∈ ds, isJsonDigit c = true) (htail : NoLeadingDigit tail) :
    ∃ pos', parseDecDigitsLoop (ds ++ tail) pos acc count =
      (ds.foldl (fun a c => a * 10 + asciiDigitVal c) acc, count + ds.length, tail, pos') := by
  induction ds generalizing pos acc count with
  | nil =>
      refine ⟨pos, ?_⟩
      cases tail with
      | nil => simp [parseDecDigitsLoop]
      | cons c r =>
          have hnd := htail c r rfl
          simp [parseDecDigitsLoop, hnd]
  | cons c rest ih =>
      have hc : isJsonDigit c = true := hds c (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, isJsonDigit x = true :=
        fun x hx => hds x (List.mem_cons_of_mem c hx)
      obtain ⟨pos', hrec⟩ :=
        ih (advanceJsonCols pos 1) (acc * 10 + asciiDigitVal c) (count + 1) hrest
      refine ⟨pos', ?_⟩
      simp only [List.cons_append, parseDecDigitsLoop, hc, ↓reduceIte, List.foldl_cons, List.length_cons]
      rw [hrec]
      have hcnt : count + 1 + rest.length = count + (rest.length + 1) := by omega
      rw [hcnt]

private theorem natToDecChars_props :
    ∀ (fuel n : Nat), n < fuel →
      (∀ c ∈ natToDecChars n, isJsonDigit c = true) ∧
      (natToDecChars n).foldl (fun a c => a * 10 + asciiDigitVal c) 0 = n ∧
      (0 < n → ∃ d r, natToDecChars n = d :: r ∧ ('1' ≤ d && d ≤ '9') = true)
  | 0, _, h => by omega
  | fuel + 1, n, h => by
      rw [natToDecChars_unfold n]
      split
      · rename_i hlt
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_singleton] at hc
          rw [hc]
          exact isJsonDigit_decDigitChar n hlt
        · simp [asciiDigitVal_decDigitChar n hlt]
        · intro hpos
          exact ⟨decDigitChar n, [], rfl, decDigitChar_pos_bounds n hpos hlt⟩
      · rename_i hge
        have hdiv : n / 10 < fuel := by omega
        have hdivPos : 0 < n / 10 := by omega
        obtain ⟨hDigits, hFold, hHead⟩ := natToDecChars_props fuel (n / 10) hdiv
        obtain ⟨d, r, hEq, hBound⟩ := hHead hdivPos
        have hmodLt : n % 10 < 10 := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc1 | hc2
          · exact hDigits c hc1
          · rw [hc2]
            exact isJsonDigit_decDigitChar (n % 10) hmodLt
        · rw [List.foldl_append, hFold]
          simp only [List.foldl_cons, List.foldl_nil, asciiDigitVal_decDigitChar (n % 10) hmodLt]
          omega
        · intro _
          exact ⟨d, r ++ [decDigitChar (n % 10)], by rw [hEq]; rfl, hBound⟩

private theorem parseJsonExponent_noCont (tail : List Char) (pos : JsonPos)
    (htail : NoNumberCont tail) :
    parseJsonExponent tail pos = .ok (0, tail, pos) := by
  cases tail with
  | nil => rfl
  | cons c r =>
      have ⟨_, _, hneE, hneE2⟩ := htail c r rfl
      unfold parseJsonExponent
      split
      · rename_i r1 heq
        exact absurd (List.cons.inj heq).1 hneE
      · rename_i r1 heq
        exact absurd (List.cons.inj heq).1 hneE2
      · rfl

private theorem parseJsonExponent_unsigned_digit (d : Char) (rest : List Char) (pos : JsonPos)
    (hd : isJsonDigit d = true) (hneM : d ≠ '-') (hneP : d ≠ '+') :
    parseJsonExponent ('e' :: d :: rest) pos =
      let (expMag, _, cs2, pos3) :=
        parseDecDigitsLoop rest (advanceJsonCols (advanceJsonCols pos 1) 1) (asciiDigitVal d) 1
      .ok (Int.ofNat expMag, cs2, pos3) := by
  have hsign :
      (match d :: rest with
        | '-' :: r => (true, r, advanceJsonCols (advanceJsonCols pos 1) 1)
        | '+' :: r => (false, r, advanceJsonCols (advanceJsonCols pos 1) 1)
        | r => (false, r, advanceJsonCols pos 1)) =
      (false, d :: rest, advanceJsonCols pos 1) := by
    split
    · rename_i r1 heq
      exact absurd (List.cons.inj heq).1 hneM
    · rename_i r1 heq
      exact absurd (List.cons.inj heq).1 hneP
    · rfl
  change
    ((let (expNeg, cs1, pos2) :=
        match d :: rest with
        | '-' :: r => (true, r, advanceJsonCols (advanceJsonCols pos 1) 1)
        | '+' :: r => (false, r, advanceJsonCols (advanceJsonCols pos 1) 1)
        | r => (false, r, advanceJsonCols pos 1)
      match cs1 with
      | d1 :: r =>
          if isJsonDigit d1 then
            let (expMag, _, cs2, pos3) :=
              parseDecDigitsLoop r (advanceJsonCols pos2 1) (asciiDigitVal d1) 1
            let expVal : Int := if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag
            .ok (expVal, cs2, pos3)
          else
            .error { pos := pos2, reason := .invalidNumber }
      | [] => .error { pos := pos2, reason := .invalidNumber }) :
      Except JsonParseError (Int × List Char × JsonPos)) = _
  dsimp only
  rw [hsign]
  simp [hd]

private theorem parseJsonExponent_int (e : Int) (tail : List Char) (pos : JsonPos)
    (htail : NoLeadingDigit tail) :
    ∃ pos', parseJsonExponent ('e' :: intToDecChars e ++ tail) pos = .ok (e, tail, pos') := by
  cases e with
  | ofNat n =>
      obtain ⟨hDigits, hFold, hHead⟩ := natToDecChars_props (n + 1) n (by omega)
      cases n with
      | zero =>
          have h0 : natToDecChars 0 = ['0'] := rfl
          obtain ⟨pos', hloop⟩ :=
            parseDecDigitsLoop_append [] tail (advanceJsonCols (advanceJsonCols pos 1) 1) 0 1 (by simp) htail
          refine ⟨pos', ?_⟩
          simp only [intToDecChars, h0, List.cons_append, List.nil_append]
          rw [parseJsonExponent_unsigned_digit '0' tail pos rfl (by decide) (by decide)]
          have hv : asciiDigitVal '0' = 0 := rfl
          rw [hv]
          simp only [List.nil_append, List.foldl_nil, List.length_nil] at hloop
          rw [hloop]
      | succ k =>
          obtain ⟨d, r, hEq, hBound⟩ := hHead (by omega)
          have hd : isJsonDigit d = true := hDigits d (by rw [hEq]; exact List.mem_cons_self ..)
          have hr : ∀ c ∈ r, isJsonDigit c = true :=
            fun c hc => hDigits c (by rw [hEq]; exact List.mem_cons_of_mem d hc)
          have hdNotSign1 : d ≠ '-' := by
            intro heq; rw [heq] at hBound; contradiction
          have hdNotSign2 : d ≠ '+' := by
            intro heq; rw [heq] at hBound; contradiction
          obtain ⟨pos', hloop⟩ :=
            parseDecDigitsLoop_append r tail (advanceJsonCols (advanceJsonCols pos 1) 1) (asciiDigitVal d) 1 hr htail
          have hFoldEq : r.foldl (fun a c => a * 10 + asciiDigitVal c) (asciiDigitVal d) = k + 1 := by
            simpa [hEq] using hFold
          refine ⟨pos', ?_⟩
          simp only [intToDecChars, List.cons_append, hEq]
          rw [parseJsonExponent_unsigned_digit d (r ++ tail) pos hd hdNotSign1 hdNotSign2]
          rw [hloop, hFoldEq]
  | negSucc k =>
      obtain ⟨hDigits, hFold, hHead⟩ := natToDecChars_props (k + 2) (k + 1) (by omega)
      obtain ⟨d, r, hEq, _⟩ := hHead (by omega)
      have hd : isJsonDigit d = true := hDigits d (by rw [hEq]; exact List.mem_cons_self ..)
      have hr : ∀ c ∈ r, isJsonDigit c = true :=
        fun c hc => hDigits c (by rw [hEq]; exact List.mem_cons_of_mem d hc)
      obtain ⟨pos', hloop⟩ :=
        parseDecDigitsLoop_append r tail
          (advanceJsonCols (advanceJsonCols (advanceJsonCols pos 1) 1) 1) (asciiDigitVal d) 1 hr htail
      have hFoldEq : r.foldl (fun a c => a * 10 + asciiDigitVal c) (asciiDigitVal d) = k + 1 := by
        simpa [hEq] using hFold
      refine ⟨pos', ?_⟩
      simp only [intToDecChars, List.cons_append, hEq, parseJsonExponent, hd, ↓reduceIte]
      rw [hloop, hFoldEq]
      rfl

private theorem parseJsonNumber_zero_nonDigit_nonDot (tail : List Char) (pos : JsonPos)
    (hnd : NoLeadingDigit tail) (hnotDot : ∀ r, tail ≠ '.' :: r) :
    parseJsonNumber ('0' :: tail) pos =
      match parseJsonExponent tail (advanceJsonCols pos 1) with
      | .error e => .error e
      | .ok (expVal, csEnd, posEnd) => .ok ({ mantissa := 0, exponent := expVal }, csEnd, posEnd) := by
  cases tail with
  | nil => rfl
  | cons c r =>
      have hcd : isJsonDigit c = false := hnd c r rfl
      change
        ((if isJsonDigit c then
          .error { pos := advanceJsonCols pos 1, reason := .invalidNumber }
        else
          let pos2 := advanceJsonCols pos 1
          match c :: r with
          | '.' :: fr =>
              let posDot := advanceJsonCols pos2 1
              match fr with
              | fd :: fr2 =>
                  if isJsonDigit fd then
                    let (mag, fracCount, csAfterFrac, posAfterFrac) :=
                      parseDecDigitsLoop fr2 (advanceJsonCols posDot 1) (asciiDigitVal fd) 1
                    match parseJsonExponent csAfterFrac posAfterFrac with
                    | .error e => .error e
                    | .ok (expVal, csEnd, posEnd) =>
                        let mantissa : Int := Int.ofNat mag
                        .ok ({ mantissa, exponent := expVal - Int.ofNat fracCount }, csEnd, posEnd)
                  else
                    .error { pos := posDot, reason := .invalidNumber }
              | [] => .error { pos := posDot, reason := .invalidNumber }
          | _ =>
              match parseJsonExponent (c :: r) pos2 with
              | .error e => .error e
              | .ok (expVal, csEnd, posEnd) =>
                  .ok ({ mantissa := 0, exponent := expVal }, csEnd, posEnd)) :
          Except JsonParseError (JsonNumber × List Char × JsonPos)) = _
      simp only [hcd, Bool.false_eq_true, ↓reduceIte]

private theorem parseJsonNumber_pos_step (d : Char) (rest : List Char) (pos : JsonPos)
    (hBound : ('1' ≤ d && d ≤ '9') = true)
    (intMag cnt : Nat) (csAfterInt : List Char) (posAfterInt : JsonPos)
    (hloop : parseDecDigitsLoop rest (advanceJsonCols pos 1) (asciiDigitVal d) 1 =
      (intMag, cnt, csAfterInt, posAfterInt))
    (hnotDot : ∀ r, csAfterInt ≠ '.' :: r) :
    parseJsonNumber (d :: rest) pos =
      match parseJsonExponent csAfterInt posAfterInt with
      | .error e => .error e
      | .ok (expVal, csEnd, posEnd) =>
          .ok ({ mantissa := Int.ofNat intMag, exponent := expVal }, csEnd, posEnd) := by
  have hdNeM : d ≠ '-' := by intro h; rw [h] at hBound; contradiction
  have hdNe0 : d ≠ '0' := by intro h; rw [h] at hBound; contradiction
  have hneg :
      (match d :: rest with
        | '-' :: r => (true, r, advanceJsonCols pos 1)
        | r => (false, r, pos)) = (false, d :: rest, pos) := by
    split
    · rename_i r1 heq
      exact absurd (List.cons.inj heq).1 hdNeM
    · rfl
  change
    ((let (neg, cs1, pos1) :=
        match d :: rest with
        | '-' :: r => (true, r, advanceJsonCols pos 1)
        | r => (false, r, pos)
      match cs1 with
      | '0' :: r =>
          match r with
          | d0 :: _ =>
              if isJsonDigit d0 then
                .error { pos := advanceJsonCols pos1 1, reason := .invalidNumber }
              else
                let pos2 := advanceJsonCols pos1 1
                match r with
                | '.' :: fr =>
                    let posDot := advanceJsonCols pos2 1
                    match fr with
                    | fd :: fr2 =>
                        if isJsonDigit fd then
                          let (mag, fracCount, csAfterFrac, posAfterFrac) :=
                            parseDecDigitsLoop fr2 (advanceJsonCols posDot 1) (asciiDigitVal fd) 1
                          match parseJsonExponent csAfterFrac posAfterFrac with
                          | .error e => .error e
                          | .ok (expVal, csEnd, posEnd) =>
                              let mantissa : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
                              .ok ({ mantissa, exponent := expVal - Int.ofNat fracCount }, csEnd, posEnd)
                        else
                          .error { pos := posDot, reason := .invalidNumber }
                    | [] => .error { pos := posDot, reason := .invalidNumber }
                | _ =>
                    match parseJsonExponent r pos2 with
                    | .error e => .error e
                    | .ok (expVal, csEnd, posEnd) =>
                        .ok ({ mantissa := 0, exponent := expVal }, csEnd, posEnd)
          | [] => .ok ({ mantissa := 0, exponent := 0 }, [], advanceJsonCols pos1 1)
      | d1 :: r =>
          if '1' ≤ d1 && d1 ≤ '9' then
            let (intMag0, _, csAfterInt0, posAfterInt0) :=
              parseDecDigitsLoop r (advanceJsonCols pos1 1) (asciiDigitVal d1) 1
            match csAfterInt0 with
            | '.' :: fr =>
                let posDot := advanceJsonCols posAfterInt0 1
                match fr with
                | fd :: fr2 =>
                    if isJsonDigit fd then
                      let (mag, fracCount, csAfterFrac, posAfterFrac) :=
                        parseDecDigitsLoop fr2 (advanceJsonCols posDot 1) (intMag0 * 10 + asciiDigitVal fd) 1
                      match parseJsonExponent csAfterFrac posAfterFrac with
                      | .error e => .error e
                      | .ok (expVal, csEnd, posEnd) =>
                          let mantissa : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
                          .ok ({ mantissa, exponent := expVal - Int.ofNat fracCount }, csEnd, posEnd)
                    else
                      .error { pos := posDot, reason := .invalidNumber }
                | [] => .error { pos := posDot, reason := .invalidNumber }
            | _ =>
                match parseJsonExponent csAfterInt0 posAfterInt0 with
                | .error e => .error e
                | .ok (expVal, csEnd, posEnd) =>
                    let mantissa : Int := if neg then -(Int.ofNat intMag0) else Int.ofNat intMag0
                    .ok ({ mantissa, exponent := expVal }, csEnd, posEnd)
          else
            .error { pos := pos1, reason := .invalidNumber }
      | [] => .error { pos := pos1, reason := .invalidNumber }) :
      Except JsonParseError (JsonNumber × List Char × JsonPos)) = _
  dsimp only
  rw [hneg]
  dsimp only
  split
  · rename_i r1 heq
    exact absurd (List.cons.inj heq).1 hdNe0
  · rename_i d1 r1 heq
    have ⟨hd1, hr1⟩ := List.cons.inj heq
    subst hd1
    subst hr1
    simp only [hBound, ↓reduceIte]
    rw [hloop]
    dsimp only
    cases hcs : csAfterInt with
    | nil => rfl
    | cons c2 r2 =>
        have hneDot : c2 ≠ '.' := fun h => hnotDot r2 (by rw [← h, hcs])
        split
        · rename_i fr heq2
          exact absurd (List.cons.inj heq2).1 hneDot
        · rfl
  · rename_i heq
    cases heq

private theorem parseJsonNumber_neg_step (d : Char) (rest : List Char) (pos : JsonPos)
    (hBound : ('1' ≤ d && d ≤ '9') = true)
    (intMag cnt : Nat) (csAfterInt : List Char) (posAfterInt : JsonPos)
    (hloop : parseDecDigitsLoop rest (advanceJsonCols (advanceJsonCols pos 1) 1) (asciiDigitVal d) 1 =
      (intMag, cnt, csAfterInt, posAfterInt))
    (hnotDot : ∀ r, csAfterInt ≠ '.' :: r) :
    parseJsonNumber ('-' :: d :: rest) pos =
      match parseJsonExponent csAfterInt posAfterInt with
      | .error e => .error e
      | .ok (expVal, csEnd, posEnd) =>
          .ok ({ mantissa := -(Int.ofNat intMag), exponent := expVal }, csEnd, posEnd) := by
  have hdNe0 : d ≠ '0' := by intro h; rw [h] at hBound; contradiction
  unfold parseJsonNumber
  dsimp only
  split
  · rename_i r1 heq
    exact absurd (List.cons.inj heq).1 hdNe0
  · rename_i d1 r1 heq
    have ⟨hd1, hr1⟩ := List.cons.inj heq
    subst hd1
    subst hr1
    simp only [hBound, ↓reduceIte]
    rw [hloop]
    dsimp only
    cases hcs : csAfterInt with
    | nil => rfl
    | cons c2 r2 =>
        have hneDot : c2 ≠ '.' := fun h => hnotDot r2 (by rw [← h, hcs])
        split
        · rename_i fr heq2
          exact absurd (List.cons.inj heq2).1 hneDot
        · rfl
  · rename_i heq
    cases heq

private theorem parseJsonNumber_render (n : JsonNumber) (tail : List Char) (pos : JsonPos)
    (htail : NoNumberCont tail) :
    ∃ pos', parseJsonNumber (renderJsonNumberChars n ++ tail) pos = .ok (n, tail, pos') := by
  have hTailNoDig : NoLeadingDigit tail := noLeadingDigit_of_noNumberCont htail
  let expTail := (if n.exponent == 0 then [] else 'e' :: intToDecChars n.exponent) ++ tail
  have hExpStep :
      ∀ (p : JsonPos), ∃ pos', parseJsonExponent expTail p = .ok (n.exponent, tail, pos') := by
    intro p
    show ∃ pos',
      parseJsonExponent ((if n.exponent == 0 then [] else 'e' :: intToDecChars n.exponent) ++ tail) p =
        .ok (n.exponent, tail, pos')
    by_cases hze : n.exponent == 0
    · have he0 : n.exponent = 0 := eq_of_beq hze
      simp only [hze, ↓reduceIte, List.nil_append]
      exact ⟨p, by rw [parseJsonExponent_noCont tail p htail, he0]⟩
    · simp only [hze, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact parseJsonExponent_int n.exponent tail p hTailNoDig
  have hExpNoDig : NoLeadingDigit expTail := by
    show NoLeadingDigit ((if n.exponent == 0 then [] else 'e' :: intToDecChars n.exponent) ++ tail)
    by_cases hze : n.exponent == 0
    · simpa [hze] using hTailNoDig
    · simp only [hze, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      intro c r heq
      cases heq
      rfl
  have hExpNotDot : ∀ r, expTail ≠ '.' :: r := by
    show ∀ r, (if n.exponent == 0 then [] else 'e' :: intToDecChars n.exponent) ++ tail ≠ '.' :: r
    by_cases hze : n.exponent == 0
    · simp only [hze, ↓reduceIte, List.nil_append]
      intro r heq
      exact (htail '.' r heq).2.1 rfl
    · simp only [hze, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      intro r heq
      cases heq
  have hRenderSplit : renderJsonNumberChars n ++ tail = intToDecChars n.mantissa ++ expTail := by
    unfold renderJsonNumberChars
    by_cases hze : n.exponent == 0
    · simp [hze, expTail]
    · simp [hze, expTail, List.append_assoc]
  rw [hRenderSplit]
  cases hm : n.mantissa with
  | ofNat m =>
      cases m with
      | zero =>
          have h0 : intToDecChars (Int.ofNat 0) = ['0'] := rfl
          rw [h0, List.singleton_append]
          rw [parseJsonNumber_zero_nonDigit_nonDot expTail pos hExpNoDig hExpNotDot]
          obtain ⟨pos', hexp⟩ := hExpStep (advanceJsonCols pos 1)
          refine ⟨pos', ?_⟩
          rw [hexp]
          cases n
          simp_all
      | succ k =>
          obtain ⟨hDigits, hFold, hHead⟩ := natToDecChars_props (k + 2) (k + 1) (by omega)
          obtain ⟨d, r, hEq, hBound⟩ := hHead (by omega)
          have hr : ∀ c ∈ r, isJsonDigit c = true :=
            fun c hc => hDigits c (by rw [hEq]; exact List.mem_cons_of_mem d hc)
          obtain ⟨pos1, hloop⟩ :=
            parseDecDigitsLoop_append r expTail (advanceJsonCols pos 1) (asciiDigitVal d) 1 hr hExpNoDig
          have hFoldEq : r.foldl (fun a c => a * 10 + asciiDigitVal c) (asciiDigitVal d) = k + 1 := by
            simpa [hEq] using hFold
          rw [hFoldEq] at hloop
          obtain ⟨pos2, hexp⟩ := hExpStep pos1
          refine ⟨pos2, ?_⟩
          simp only [intToDecChars, hEq, List.cons_append]
          rw [parseJsonNumber_pos_step d (r ++ expTail) pos hBound (k + 1) (1 + r.length) expTail pos1 hloop hExpNotDot]
          rw [hexp]
          cases n
          simp_all
  | negSucc k =>
      obtain ⟨hDigits, hFold, hHead⟩ := natToDecChars_props (k + 2) (k + 1) (by omega)
      obtain ⟨d, r, hEq, hBound⟩ := hHead (by omega)
      have hr : ∀ c ∈ r, isJsonDigit c = true :=
        fun c hc => hDigits c (by rw [hEq]; exact List.mem_cons_of_mem d hc)
      obtain ⟨pos1, hloop⟩ :=
        parseDecDigitsLoop_append r expTail
          (advanceJsonCols (advanceJsonCols pos 1) 1) (asciiDigitVal d) 1 hr hExpNoDig
      have hFoldEq : r.foldl (fun a c => a * 10 + asciiDigitVal c) (asciiDigitVal d) = k + 1 := by
        simpa [hEq] using hFold
      rw [hFoldEq] at hloop
      obtain ⟨pos2, hexp⟩ := hExpStep pos1
      refine ⟨pos2, ?_⟩
      simp only [intToDecChars, hEq, List.cons_append]
      rw [parseJsonNumber_neg_step d (r ++ expTail) pos hBound (k + 1) (1 + r.length) expTail pos1 hloop hExpNotDot]
      rw [hexp]
      cases n
      simp_all
      rfl

mutual
  private def JsonValue.fuelNeed : JsonValue → Nat
    | .null => 1
    | .bool _ => 1
    | .num _ => 1
    | .str _ => 1
    | .arr [] => 1
    | .arr (x :: xs) => 1 + JsonValue.listFuelNeed (x :: xs)
    | .obj [] => 1
    | .obj (e :: xs) => 1 + JsonValue.entriesFuelNeed (e :: xs)

  private def JsonValue.listFuelNeed : List JsonValue → Nat
    | [] => 0
    | [x] => 1 + JsonValue.fuelNeed x
    | x :: y :: xs => 1 + max (JsonValue.fuelNeed x) (JsonValue.listFuelNeed (y :: xs))

  private def JsonValue.entriesFuelNeed : List (String × JsonValue) → Nat
    | [] => 0
    | [(_, v)] => 1 + JsonValue.fuelNeed v
    | (_, v) :: e :: xs => 1 + max (JsonValue.fuelNeed v) (JsonValue.entriesFuelNeed (e :: xs))
end

private theorem renderJsonNumberChars_nonempty (n : JsonNumber) :
    ∃ c r, renderJsonNumberChars n = c :: r ∧ (c == '-' || isJsonDigit c) = true := by
  unfold renderJsonNumberChars
  cases hm : n.mantissa with
  | ofNat m =>
      cases m with
      | zero =>
          by_cases hze : n.exponent == 0
          · refine ⟨'0', [], ?_, rfl⟩
            simp [hze, intToDecChars, natToDecChars, natToDecLoop, decDigitChar]
          · refine ⟨'0', 'e' :: intToDecChars n.exponent, ?_, rfl⟩
            simp [hze, intToDecChars, natToDecChars, natToDecLoop, decDigitChar]
      | succ k =>
          obtain ⟨hDigits, _, hHead⟩ := natToDecChars_props (k + 2) (k + 1) (by omega)
          obtain ⟨d, r, hEq, _⟩ := hHead (by omega)
          have hd : isJsonDigit d = true := hDigits d (by rw [hEq]; exact List.mem_cons_self ..)
          by_cases hze : n.exponent == 0
          · refine ⟨d, r, ?_, by simp [hd]⟩
            simp [hze, intToDecChars, hEq]
          · refine ⟨d, r ++ ('e' :: intToDecChars n.exponent), ?_, by simp [hd]⟩
            simp [hze, intToDecChars, hEq]
  | negSucc k =>
      by_cases hze : n.exponent == 0
      · refine ⟨'-', natToDecChars (k + 1), ?_, rfl⟩
        simp [hze, intToDecChars]
      · refine ⟨'-', natToDecChars (k + 1) ++ ('e' :: intToDecChars n.exponent), ?_, rfl⟩
        simp [hze, intToDecChars]

private theorem isJsonWs_false_of_numStart (c : Char) (h : (c == '-' || isJsonDigit c) = true) :
    isJsonWs c = false := by
  cases hm : c == '-'
  · simp [hm] at h
    unfold isJsonDigit at h
    unfold isJsonWs
    have h1 : '0'.val ≤ c.val := (Bool.and_eq_true _ _ ▸ h).1 |> of_decide_eq_true
    have h2 : c.val ≤ '9'.val := (Bool.and_eq_true _ _ ▸ h).2 |> of_decide_eq_true
    have hne1 : (c == ' ') = false := by
      cases hEq : c == ' '
      · rfl
      · have := eq_of_beq hEq; subst this; contradiction
    have hne2 : (c == '\t') = false := by
      cases hEq : c == '\t'
      · rfl
      · have := eq_of_beq hEq; subst this; contradiction
    have hne3 : (c == '\n') = false := by
      cases hEq : c == '\n'
      · rfl
      · have := eq_of_beq hEq; subst this; contradiction
    have hne4 : (c == '\r') = false := by
      cases hEq : c == '\r'
      · rfl
      · have := eq_of_beq hEq; subst this; contradiction
    simp [hne1, hne2, hne3, hne4]
  · rw [eq_of_beq hm]; rfl

private theorem isJsonWs_quote : isJsonWs '"' = false := rfl
private theorem isJsonWs_lbracket : isJsonWs '[' = false := rfl
private theorem isJsonWs_rbracket : isJsonWs ']' = false := rfl
private theorem isJsonWs_lbrace : isJsonWs '{' = false := rfl
private theorem isJsonWs_rbrace : isJsonWs '}' = false := rfl
private theorem isJsonWs_comma : isJsonWs ',' = false := rfl
private theorem isJsonWs_colon : isJsonWs ':' = false := rfl

private theorem parseJsonValue_numStart (c : Char) (rest : List Char) (pos : JsonPos)
    (remDepth fuel : Nat) (hStart : (c == '-' || isJsonDigit c) = true) :
    parseJsonValue (c :: rest) pos remDepth (fuel + 1) =
      match parseJsonNumber (c :: rest) pos with
      | .error e => .error e
      | .ok (n, cs2, pos2) => .ok (.num n, cs2, pos2) := by
  have hNotWs : isJsonWs c = false := isJsonWs_false_of_numStart c hStart
  have h1 : c ≠ 'n' := fun h => by rw [h] at hStart; contradiction
  have h2 : c ≠ 't' := fun h => by rw [h] at hStart; contradiction
  have h3 : c ≠ 'f' := fun h => by rw [h] at hStart; contradiction
  have h4 : c ≠ '"' := fun h => by rw [h] at hStart; contradiction
  have h5 : c ≠ '[' := fun h => by rw [h] at hStart; contradiction
  have h6 : c ≠ '{' := fun h => by rw [h] at hStart; contradiction
  conv => lhs; unfold parseJsonValue
  simp only [skipJsonWs, hNotWs, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i heq; cases heq
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h1
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h2
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h3
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h4
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h5
  · rename_i r heq; exact absurd (List.cons.inj heq).1 h6
  · rename_i c1 r1 _ _ _ _ _ _ heq
    have ⟨hc, hr⟩ := List.cons.inj heq
    subst hc
    subst hr
    rw [hStart]
    rfl

mutual
  private theorem fuelNeed_le_renderLen :
      ∀ v : JsonValue, v.fuelNeed ≤ 2 * (renderJsonChars v).length
    | .null => by decide
    | .bool true => by decide
    | .bool false => by decide
    | .num n => by
        obtain ⟨c, r, hEq, _⟩ := renderJsonNumberChars_nonempty n
        simp only [JsonValue.fuelNeed, renderJsonChars, hEq, List.length_cons]
        omega
    | .str s => by
        simp only [JsonValue.fuelNeed, renderJsonChars, renderJsonStringChars,
          List.length_cons, List.length_append]
        omega
    | .arr [] => by decide
    | .arr (x :: xs) => by
        have h := listFuelNeed_le_renderLen (x :: xs)
        simp only [JsonValue.fuelNeed, renderJsonChars, List.length_cons, List.length_append]
        omega
    | .obj [] => by decide
    | .obj (e :: xs) => by
        have h := entriesFuelNeed_le_renderLen (e :: xs)
        simp only [JsonValue.fuelNeed, renderJsonChars, List.length_cons, List.length_append]
        omega

  private theorem listFuelNeed_le_renderLen :
      ∀ items : List JsonValue, JsonValue.listFuelNeed items ≤ 2 * (renderJsonListChars items).length + 1
    | [] => by simp [JsonValue.listFuelNeed]
    | [x] => by
        have hx := fuelNeed_le_renderLen x
        simp only [JsonValue.listFuelNeed, renderJsonListChars]
        omega
    | x :: y :: xs => by
        have hx := fuelNeed_le_renderLen x
        have hxs := listFuelNeed_le_renderLen (y :: xs)
        simp only [JsonValue.listFuelNeed, renderJsonListChars, List.length_append, List.length_cons]
        omega

  private theorem entriesFuelNeed_le_renderLen :
      ∀ entries : List (String × JsonValue),
        JsonValue.entriesFuelNeed entries ≤ 2 * (renderJsonEntriesChars entries).length + 1
    | [] => by simp [JsonValue.entriesFuelNeed]
    | [(k, v)] => by
        have hv := fuelNeed_le_renderLen v
        simp only [JsonValue.entriesFuelNeed, renderJsonEntriesChars,
          List.length_append, List.length_cons]
        omega
    | (k, v) :: e :: xs => by
        have hv := fuelNeed_le_renderLen v
        have hxs := entriesFuelNeed_le_renderLen (e :: xs)
        simp only [JsonValue.entriesFuelNeed, renderJsonEntriesChars,
          List.length_append, List.length_cons]
        omega
end

private theorem noNumberCont_nil : NoNumberCont [] :=
  fun _ _ h => by cases h

private theorem noNumberCont_comma (r : List Char) : NoNumberCont (',' :: r) := by
  intro c rest h
  cases h
  exact ⟨rfl, by decide, by decide, by decide⟩

private theorem noNumberCont_rbracket (r : List Char) : NoNumberCont (']' :: r) := by
  intro c rest h
  cases h
  exact ⟨rfl, by decide, by decide, by decide⟩

private theorem noNumberCont_rbrace (r : List Char) : NoNumberCont ('}' :: r) := by
  intro c rest h
  cases h
  exact ⟨rfl, by decide, by decide, by decide⟩

private theorem renderJsonChars_head_props (v : JsonValue) :
    ∃ c r, renderJsonChars v = c :: r ∧ isJsonWs c = false ∧ c ≠ ']' := by
  cases v with
  | null => exact ⟨'n', _, rfl, rfl, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, rfl, by decide⟩
  | num n =>
      obtain ⟨c, r0, hEq0, hS0⟩ := renderJsonNumberChars_nonempty n
      refine ⟨c, r0, hEq0, isJsonWs_false_of_numStart c hS0, ?_⟩
      intro h; rw [h] at hS0; contradiction
  | str s => exact ⟨'"', _, rfl, rfl, by decide⟩
  | arr _ => exact ⟨'[', _, rfl, rfl, by decide⟩
  | obj _ => exact ⟨'{', _, rfl, rfl, by decide⟩

mutual
  private theorem parseJsonValue_render :
      ∀ (v : JsonValue) (tail : List Char) (pos : JsonPos) (remDepth fuel : Nat),
        v.UniqueKeys →
        v.depth ≤ remDepth →
        v.fuelNeed ≤ fuel →
        NoNumberCont tail →
        ∃ pos', parseJsonValue (renderJsonChars v ++ tail) pos remDepth fuel = .ok (v, tail, pos')
    | .null, tail, pos, _, fuel, _, _, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            refine ⟨advanceJsonCols pos 4, ?_⟩
            simp [renderJsonChars, parseJsonValue, skipJsonWs, isJsonWs]
    | .bool true, tail, pos, _, fuel, _, _, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            refine ⟨advanceJsonCols pos 4, ?_⟩
            simp [renderJsonChars, parseJsonValue, skipJsonWs, isJsonWs]
    | .bool false, tail, pos, _, fuel, _, _, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            refine ⟨advanceJsonCols pos 5, ?_⟩
            simp [renderJsonChars, parseJsonValue, skipJsonWs, isJsonWs]
    | .num n, tail, pos, remDepth, fuel, _, _, hFuel, hTail => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            obtain ⟨c, r, hNumEq, hNumStart⟩ := renderJsonNumberChars_nonempty n
            obtain ⟨pos', hNum⟩ := parseJsonNumber_render n tail pos hTail
            refine ⟨pos', ?_⟩
            simp only [renderJsonChars, hNumEq, List.cons_append]
            rw [parseJsonValue_numStart c (r ++ tail) pos remDepth f hNumStart]
            rw [← List.cons_append, ← hNumEq, hNum]
    | .str s, tail, pos, _, fuel, _, _, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            obtain ⟨pos', hStr⟩ :=
              parseJsonStringChars_escapeJsonChars s.toList tail [] (advanceJsonCols pos 1)
            refine ⟨pos', ?_⟩
            simp only [renderJsonChars, renderJsonStringChars, List.cons_append, List.append_assoc,
              List.nil_append, parseJsonValue, skipJsonWs, isJsonWs_quote, Bool.false_eq_true, ↓reduceIte]
            rw [hStr]
            simp [String.ofList_toList]
    | .arr [], tail, pos, remDepth, fuel, _, hDepth, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            cases remDepth with
            | zero => simp [JsonValue.depth] at hDepth
            | succ d =>
                refine ⟨advanceJsonCols (advanceJsonCols pos 1) 1, ?_⟩
                simp [renderJsonChars, renderJsonListChars, parseJsonValue, skipJsonWs,
                  isJsonWs_lbracket, isJsonWs_rbracket]
    | .arr (x :: xs), tail, pos, remDepth, fuel, hUniq, hDepth, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            cases remDepth with
            | zero => simp [JsonValue.depth] at hDepth
            | succ d =>
                obtain ⟨cx, rx, hCxEq, hCxWs, hCxNe⟩ := renderJsonChars_head_props x
                have hBodyHead :
                    ∃ rest, renderJsonListChars (x :: xs) ++ ']' :: tail = cx :: rest := by
                  cases xs with
                  | nil => exact ⟨rx ++ ']' :: tail, by simp [renderJsonListChars, hCxEq]⟩
                  | cons y ys =>
                      exact ⟨rx ++ ',' :: renderJsonListChars (y :: ys) ++ ']' :: tail,
                        by simp [renderJsonListChars, hCxEq, List.append_assoc]⟩
                obtain ⟨bodyRest, hBodyEq⟩ := hBodyHead
                have hDepth' : JsonValue.depthList (x :: xs) ≤ d := by
                  rw [JsonValue.depth] at hDepth
                  omega
                have hFuel' : JsonValue.listFuelNeed (x :: xs) ≤ f := by
                  rw [JsonValue.fuelNeed] at hFuel
                  omega
                obtain ⟨pos', hArr⟩ :=
                  parseJsonArrayLoop_render (x :: xs) [] tail (advanceJsonCols pos 1) d f
                    (by simp) hUniq hDepth' hFuel'
                refine ⟨pos', ?_⟩
                simp only [renderJsonChars, List.cons_append, List.append_assoc, List.nil_append,
                  parseJsonValue, skipJsonWs, isJsonWs_lbracket, Bool.false_eq_true, ↓reduceIte]
                rw [hBodyEq]
                simp only [skipJsonWs, hCxWs, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i r1 heq
                  exact absurd (List.cons.inj heq).1 hCxNe
                · rw [← hBodyEq]
                  simpa using hArr
    | .obj [], tail, pos, remDepth, fuel, _, hDepth, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            cases remDepth with
            | zero => simp [JsonValue.depth] at hDepth
            | succ d =>
                refine ⟨advanceJsonCols (advanceJsonCols pos 1) 1, ?_⟩
                simp [renderJsonChars, renderJsonEntriesChars, parseJsonValue, skipJsonWs,
                  isJsonWs_lbrace, isJsonWs_rbrace]
    | .obj ((k, v) :: xs), tail, pos, remDepth, fuel, hUniq, hDepth, hFuel, _ => by
        cases fuel with
        | zero => simp [JsonValue.fuelNeed] at hFuel
        | succ f =>
            cases remDepth with
            | zero => simp [JsonValue.depth] at hDepth
            | succ d =>
                have hDepth' : JsonValue.depthEntries ((k, v) :: xs) ≤ d := by
                  rw [JsonValue.depth] at hDepth
                  omega
                have hFuel' : JsonValue.entriesFuelNeed ((k, v) :: xs) ≤ f := by
                  rw [JsonValue.fuelNeed] at hFuel
                  omega
                obtain ⟨pos', hObj⟩ :=
                  parseJsonObjectLoop_render ((k, v) :: xs) [] tail (advanceJsonCols pos 1) d f
                    (by simp) hUniq (by intro _ _; rfl) hDepth' hFuel'
                refine ⟨pos', ?_⟩
                have hBodyHead :
                    ∃ rest, renderJsonEntriesChars ((k, v) :: xs) ++ '}' :: tail = '"' :: rest := by
                  cases xs with
                  | nil =>
                      exact ⟨escapeJsonChars k.toList ++ '"' :: ':' :: renderJsonChars v ++ '}' :: tail,
                        by simp [renderJsonEntriesChars, renderJsonStringChars, List.append_assoc]⟩
                  | cons e es =>
                      exact ⟨escapeJsonChars k.toList ++ '"' :: ':' :: renderJsonChars v ++
                          ',' :: renderJsonEntriesChars (e :: es) ++ '}' :: tail,
                        by simp [renderJsonEntriesChars, renderJsonStringChars, List.append_assoc]⟩
                obtain ⟨bodyRest, hBodyEq⟩ := hBodyHead
                simp only [renderJsonChars, List.cons_append, List.append_assoc, List.nil_append,
                  parseJsonValue, skipJsonWs, isJsonWs_lbrace, Bool.false_eq_true, ↓reduceIte]
                rw [hBodyEq]
                simp only [skipJsonWs, isJsonWs_quote, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i r1 heq
                  have hq : '"' = '}' := (List.cons.inj heq).1
                  contradiction
                · rw [← hBodyEq]
                  simpa using hObj

  private theorem parseJsonArrayLoop_render :
      ∀ (items acc : List JsonValue) (tail : List Char) (pos : JsonPos) (remDepth fuel : Nat),
        items ≠ [] →
        JsonValue.UniqueKeysList items →
        JsonValue.depthList items ≤ remDepth →
        JsonValue.listFuelNeed items ≤ fuel →
        ∃ pos',
          parseJsonArrayLoop (renderJsonListChars items ++ ']' :: tail) pos remDepth acc fuel =
            .ok (.arr (acc.reverse ++ items), tail, pos')
    | [], _, _, _, _, _, hNe, _, _, _ => absurd rfl hNe
    | [x], acc, tail, pos, remDepth, fuel, _, hUniq, hDepth, hFuel => by
        cases fuel with
        | zero => simp [JsonValue.listFuelNeed] at hFuel
        | succ f =>
            have hxUniq : x.UniqueKeys := hUniq.1
            have hxDepth : x.depth ≤ remDepth := by
              rw [JsonValue.depthList] at hDepth
              omega
            have hxFuel : x.fuelNeed ≤ f := by
              rw [JsonValue.listFuelNeed] at hFuel
              omega
            obtain ⟨pos1, hVal⟩ :=
              parseJsonValue_render x (']' :: tail) pos remDepth f hxUniq hxDepth hxFuel (noNumberCont_rbracket tail)
            refine ⟨advanceJsonCols pos1 1, ?_⟩
            simp only [renderJsonListChars, parseJsonArrayLoop]
            rw [hVal]
            simp [skipJsonWs, isJsonWs_rbracket]
    | x :: y :: xs, acc, tail, pos, remDepth, fuel, _, hUniq, hDepth, hFuel => by
        cases fuel with
        | zero => simp [JsonValue.listFuelNeed] at hFuel
        | succ f =>
            have hxUniq : x.UniqueKeys := hUniq.1
            have hxsUniq : JsonValue.UniqueKeysList (y :: xs) := hUniq.2
            have hxDepth : x.depth ≤ remDepth := by
              rw [JsonValue.depthList] at hDepth
              omega
            have hxsDepth : JsonValue.depthList (y :: xs) ≤ remDepth := by
              rw [JsonValue.depthList] at hDepth
              omega
            have hxFuel : x.fuelNeed ≤ f := by
              rw [JsonValue.listFuelNeed] at hFuel
              omega
            have hxsFuel : JsonValue.listFuelNeed (y :: xs) ≤ f := by
              rw [JsonValue.listFuelNeed] at hFuel
              omega
            obtain ⟨pos1, hVal⟩ :=
              parseJsonValue_render x (',' :: (renderJsonListChars (y :: xs) ++ ']' :: tail)) pos remDepth f
                hxUniq hxDepth hxFuel
                (noNumberCont_comma (renderJsonListChars (y :: xs) ++ ']' :: tail))
            obtain ⟨pos2, hRest⟩ :=
              parseJsonArrayLoop_render (y :: xs) (x :: acc) tail (advanceJsonCols pos1 1) remDepth f
                (by simp) hxsUniq hxsDepth hxsFuel
            refine ⟨pos2, ?_⟩
            simp only [renderJsonListChars, List.append_assoc, List.cons_append, parseJsonArrayLoop]
            rw [hVal]
            simp only [skipJsonWs, isJsonWs_comma, Bool.false_eq_true, ↓reduceIte]
            simpa [List.reverse_cons, List.append_assoc] using hRest

  private theorem parseJsonObjectLoop_render :
      ∀ (entries acc : List (String × JsonValue)) (tail : List Char) (pos : JsonPos)
        (remDepth fuel : Nat),
        entries ≠ [] →
        (entries.map Prod.fst).Nodup ∧ JsonValue.UniqueKeysEntries entries →
        (∀ p ∈ entries, jsonEntriesHaveKey acc p.1 = false) →
        JsonValue.depthEntries entries ≤ remDepth →
        JsonValue.entriesFuelNeed entries ≤ fuel →
        ∃ pos',
          parseJsonObjectLoop (renderJsonEntriesChars entries ++ '}' :: tail) pos remDepth acc fuel =
            .ok (.obj (acc.reverse ++ entries), tail, pos')
    | [], _, _, _, _, _, hNe, _, _, _, _ => absurd rfl hNe
    | [(k, v)], acc, tail, pos, remDepth, fuel, _, hUniq, hDisj, hDepth, hFuel => by
        cases fuel with
        | zero => simp [JsonValue.entriesFuelNeed] at hFuel
        | succ f =>
            have hNotDup : jsonEntriesHaveKey acc k = false :=
              hDisj (k, v) (List.mem_cons_self ..)
            have hvUniq : v.UniqueKeys := hUniq.2.1
            have hvDepth : v.depth ≤ remDepth := by
              rw [JsonValue.depthEntries] at hDepth
              omega
            have hvFuel : v.fuelNeed ≤ f := by
              rw [JsonValue.entriesFuelNeed] at hFuel
              omega
            obtain ⟨posK, hKey⟩ :=
              parseJsonStringChars_escapeJsonChars k.toList
                (':' :: (renderJsonChars v ++ '}' :: tail)) [] (advanceJsonCols pos 1)
            obtain ⟨posV, hVal⟩ :=
              parseJsonValue_render v ('}' :: tail) (advanceJsonCols posK 1) remDepth f
                hvUniq hvDepth hvFuel (noNumberCont_rbrace tail)
            refine ⟨advanceJsonCols posV 1, ?_⟩
            simp only [renderJsonEntriesChars, renderJsonStringChars, List.cons_append,
              List.append_assoc, List.nil_append, parseJsonObjectLoop,
              skipJsonWs, isJsonWs_quote, Bool.false_eq_true, ↓reduceIte]
            rw [hKey]
            simp only [List.reverse_nil, List.nil_append, String.ofList_toList, hNotDup,
              Bool.false_eq_true, ↓reduceIte, skipJsonWs, isJsonWs_colon]
            rw [hVal]
            simp [skipJsonWs, isJsonWs_rbrace]
    | (k, v) :: e :: xs, acc, tail, pos, remDepth, fuel, _, hUniq, hDisj, hDepth, hFuel => by
        cases fuel with
        | zero => simp [JsonValue.entriesFuelNeed] at hFuel
        | succ f =>
            have hNotDup : jsonEntriesHaveKey acc k = false :=
              hDisj (k, v) (List.mem_cons_self ..)
            have hNodupPair : k ∉ ((e :: xs).map Prod.fst) ∧ ((e :: xs).map Prod.fst).Nodup := by
              simpa [List.nodup_cons] using hUniq.1
            have hvUniq : v.UniqueKeys := hUniq.2.1
            have hxsUniq : ((e :: xs).map Prod.fst).Nodup ∧ JsonValue.UniqueKeysEntries (e :: xs) :=
              ⟨hNodupPair.2, hUniq.2.2⟩
            have hDisjNext : ∀ p ∈ e :: xs, jsonEntriesHaveKey ((k, v) :: acc) p.1 = false := by
              intro p hp
              have hpOld : jsonEntriesHaveKey acc p.1 = false :=
                hDisj p (List.mem_cons_of_mem (k, v) hp)
              have hpNe : (k == p.1) = false := by
                cases hkp : k == p.1
                · rfl
                · have heq : k = p.1 := eq_of_beq hkp
                  exact absurd (by rw [heq]; exact List.mem_map_of_mem (f := Prod.fst) hp) hNodupPair.1
              simp only [jsonEntriesHaveKey, List.any_cons, hpNe, Bool.false_or]
              exact hpOld
            have hvDepth : v.depth ≤ remDepth := by
              rw [JsonValue.depthEntries] at hDepth
              omega
            have hxsDepth : JsonValue.depthEntries (e :: xs) ≤ remDepth := by
              rw [JsonValue.depthEntries] at hDepth
              omega
            have hvFuel : v.fuelNeed ≤ f := by
              rw [JsonValue.entriesFuelNeed] at hFuel
              omega
            have hxsFuel : JsonValue.entriesFuelNeed (e :: xs) ≤ f := by
              rw [JsonValue.entriesFuelNeed] at hFuel
              omega
            let restObjChars := renderJsonEntriesChars (e :: xs) ++ '}' :: tail
            obtain ⟨posK, hKey⟩ :=
              parseJsonStringChars_escapeJsonChars k.toList
                (':' :: (renderJsonChars v ++ ',' :: restObjChars)) [] (advanceJsonCols pos 1)
            obtain ⟨posV, hVal⟩ :=
              parseJsonValue_render v (',' :: restObjChars) (advanceJsonCols posK 1) remDepth f
                hvUniq hvDepth hvFuel (noNumberCont_comma restObjChars)
            obtain ⟨posEnd, hRest⟩ :=
              parseJsonObjectLoop_render (e :: xs) ((k, v) :: acc) tail (advanceJsonCols posV 1)
                remDepth f (by simp) hxsUniq hDisjNext hxsDepth hxsFuel
            refine ⟨posEnd, ?_⟩
            simp only [renderJsonEntriesChars, renderJsonStringChars, List.cons_append,
              List.append_assoc, List.nil_append, parseJsonObjectLoop,
              skipJsonWs, isJsonWs_quote, Bool.false_eq_true, ↓reduceIte]
            rw [hKey]
            simp only [List.reverse_nil, List.nil_append, String.ofList_toList, hNotDup,
              Bool.false_eq_true, ↓reduceIte, skipJsonWs, isJsonWs_colon]
            rw [hVal]
            simp only [skipJsonWs, isJsonWs_comma, Bool.false_eq_true, ↓reduceIte]
            simpa [restObjChars, List.reverse_cons, List.append_assoc] using hRest
end

theorem parseJson_renderJson (v : JsonValue) (maxDepth : Nat)
    (hUniq : v.UniqueKeys) (hDepth : v.depth ≤ maxDepth) :
    parseJson (renderJson v) maxDepth = .ok v := by
  unfold parseJson renderJson
  rw [String.toList_ofList]
  dsimp only
  have hFuel : v.fuelNeed ≤ 2 * (renderJsonChars v).length + 2 := by
    have h := fuelNeed_le_renderLen v
    omega
  obtain ⟨pos', hVal⟩ :=
    parseJsonValue_render v [] { line := 1, column := 1 } maxDepth
      (2 * (renderJsonChars v).length + 2) hUniq hDepth hFuel noNumberCont_nil
  simp only [List.append_nil] at hVal
  rw [hVal]
  rfl

theorem parseJson_renderJson_null (maxDepth : Nat) :
    parseJson (renderJson .null) maxDepth = .ok .null :=
  parseJson_renderJson .null maxDepth trivial (Nat.zero_le maxDepth)

theorem parseJson_renderJson_bool (b : Bool) (maxDepth : Nat) :
    parseJson (renderJson (.bool b)) maxDepth = .ok (.bool b) :=
  parseJson_renderJson (.bool b) maxDepth trivial (Nat.zero_le maxDepth)

theorem parseJson_renderJson_num (n : JsonNumber) (maxDepth : Nat) :
    parseJson (renderJson (.num n)) maxDepth = .ok (.num n) :=
  parseJson_renderJson (.num n) maxDepth trivial (Nat.zero_le maxDepth)

theorem parseJson_renderJson_int (n : Int) (maxDepth : Nat) :
    parseJson (renderJson (JsonValue.ofInt n)) maxDepth = .ok (JsonValue.ofInt n) :=
  parseJson_renderJson_num (JsonNumber.ofInt n) maxDepth

theorem parseJson_renderJson_str (s : String) (maxDepth : Nat) :
    parseJson (renderJson (.str s)) maxDepth = .ok (.str s) :=
  parseJson_renderJson (.str s) maxDepth trivial (Nat.zero_le maxDepth)

private theorem uniqueKeysList_append :
    ∀ {xs ys : List JsonValue},
      JsonValue.UniqueKeysList xs → JsonValue.UniqueKeysList ys →
      JsonValue.UniqueKeysList (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, uniqueKeysList_append hxs hy⟩

private theorem uniqueKeysList_reverse :
    ∀ {xs : List JsonValue}, JsonValue.UniqueKeysList xs → JsonValue.UniqueKeysList xs.reverse
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => by
      rw [List.reverse_cons]
      exact uniqueKeysList_append (uniqueKeysList_reverse hxs) ⟨hx, trivial⟩

private theorem uniqueKeysEntries_append :
    ∀ {xs ys : List (String × JsonValue)},
      JsonValue.UniqueKeysEntries xs → JsonValue.UniqueKeysEntries ys →
      JsonValue.UniqueKeysEntries (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, uniqueKeysEntries_append hxs hy⟩

private theorem uniqueKeysEntries_reverse :
    ∀ {xs : List (String × JsonValue)},
      JsonValue.UniqueKeysEntries xs → JsonValue.UniqueKeysEntries xs.reverse
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => by
      rw [List.reverse_cons]
      exact uniqueKeysEntries_append (uniqueKeysEntries_reverse hxs) ⟨hx, trivial⟩

private theorem depthList_append :
    ∀ (xs ys : List JsonValue),
      JsonValue.depthList (xs ++ ys) = max (JsonValue.depthList xs) (JsonValue.depthList ys)
  | [], ys => by simp [JsonValue.depthList]
  | x :: xs, ys => by
      simp [JsonValue.depthList, depthList_append xs ys, Nat.max_assoc]

private theorem depthList_reverse :
    ∀ (xs : List JsonValue), JsonValue.depthList xs.reverse = JsonValue.depthList xs
  | [] => rfl
  | x :: xs => by
      rw [List.reverse_cons, depthList_append, depthList_reverse xs]
      simp [JsonValue.depthList, Nat.max_comm]

private theorem depthEntries_append :
    ∀ (xs ys : List (String × JsonValue)),
      JsonValue.depthEntries (xs ++ ys) = max (JsonValue.depthEntries xs) (JsonValue.depthEntries ys)
  | [], ys => by simp [JsonValue.depthEntries]
  | (_, v) :: xs, ys => by
      simp [JsonValue.depthEntries, depthEntries_append xs ys, Nat.max_assoc]

private theorem depthEntries_reverse :
    ∀ (xs : List (String × JsonValue)), JsonValue.depthEntries xs.reverse = JsonValue.depthEntries xs
  | [] => rfl
  | (_, v) :: xs => by
      rw [List.reverse_cons, depthEntries_append, depthEntries_reverse xs]
      simp [JsonValue.depthEntries, Nat.max_comm]

private theorem not_mem_map_fst_of_jsonEntriesHaveKey_false {acc : List (String × JsonValue)} {k : String}
    (h : jsonEntriesHaveKey acc k = false) : k ∉ acc.map Prod.fst := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨p, hp, hpk⟩ := hmem
  unfold jsonEntriesHaveKey at h
  rw [List.any_eq_false] at h
  have hne := h p hp
  simp [hpk] at hne

private theorem parseJson_invariants_aux :
    ∀ (fuel : Nat),
      (∀ (cs : List Char) (pos : JsonPos) (remDepth : Nat) (v : JsonValue) (rest : List Char) (pos' : JsonPos),
        parseJsonValue cs pos remDepth fuel = .ok (v, rest, pos') →
        v.UniqueKeys ∧ v.depth ≤ remDepth) ∧
      (∀ (cs : List Char) (pos : JsonPos) (remDepth : Nat) (acc : List JsonValue)
        (v : JsonValue) (rest : List Char) (pos' : JsonPos),
        JsonValue.UniqueKeysList acc →
        JsonValue.depthList acc ≤ remDepth →
        parseJsonArrayLoop cs pos remDepth acc fuel = .ok (v, rest, pos') →
        v.UniqueKeys ∧ v.depth ≤ remDepth + 1) ∧
      (∀ (cs : List Char) (pos : JsonPos) (remDepth : Nat) (acc : List (String × JsonValue))
        (v : JsonValue) (rest : List Char) (pos' : JsonPos),
        (acc.map Prod.fst).Nodup →
        JsonValue.UniqueKeysEntries acc →
        JsonValue.depthEntries acc ≤ remDepth →
        parseJsonObjectLoop cs pos remDepth acc fuel = .ok (v, rest, pos') →
        v.UniqueKeys ∧ v.depth ≤ remDepth + 1)
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [parseJsonValue] at h,
          fun _ _ _ _ _ _ _ _ _ h => by simp [parseJsonArrayLoop] at h,
          fun _ _ _ _ _ _ _ _ _ _ h => by simp [parseJsonObjectLoop] at h⟩
  | fuel + 1 => by
      obtain ⟨ihVal, ihArr, ihObj⟩ := parseJson_invariants_aux fuel
      refine ⟨?_, ?_, ?_⟩
      · intro cs pos remDepth v rest pos' h
        unfold parseJsonValue at h
        dsimp only at h
        split at h
        · cases h
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · split at h
          · cases h
          · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · cases remDepth with
          | zero => cases h
          | succ d =>
              dsimp only at h
              split at h
              · cases h; exact ⟨trivial, by simp [JsonValue.depth, JsonValue.depthList]⟩
              · exact ihArr _ _ d [] v rest pos' trivial (Nat.zero_le _) h
        · cases remDepth with
          | zero => cases h
          | succ d =>
              dsimp only at h
              split at h
              · cases h
                exact ⟨⟨List.nodup_nil, trivial⟩, by simp [JsonValue.depth, JsonValue.depthEntries]⟩
              · exact ihObj _ _ d [] v rest pos' List.nodup_nil trivial (Nat.zero_le _) h
        · split at h
          · split at h
            · cases h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
          · cases h
      · intro cs pos remDepth acc v rest pos' hAccU hAccD h
        unfold parseJsonArrayLoop at h
        split at h
        · cases h
        · rename_i v1 cs1 pos1 hV1
          obtain ⟨hV1U, hV1D⟩ := ihVal _ _ remDepth v1 cs1 pos1 hV1
          dsimp only at h
          split at h
          · cases h
            refine ⟨uniqueKeysList_reverse ⟨hV1U, hAccU⟩, ?_⟩
            simp only [JsonValue.depth, depthList_reverse, JsonValue.depthList]
            omega
          · exact ihArr _ _ remDepth (v1 :: acc) v rest pos' ⟨hV1U, hAccU⟩
              (by simp only [JsonValue.depthList]; omega) h
          · cases h
          · cases h
      · intro cs pos remDepth acc v rest pos' hAccNd hAccU hAccD h
        unfold parseJsonObjectLoop at h
        dsimp only at h
        split at h
        · split at h
          · cases h
          · rename_i key cs2 pos2 _
            split at h
            · cases h
            · rename_i hNotDup
              have hNotDupF : jsonEntriesHaveKey acc key = false := by
                cases hdk : jsonEntriesHaveKey acc key
                · rfl
                · exact absurd hdk hNotDup
              have hKeyNotMem : key ∉ acc.map Prod.fst :=
                not_mem_map_fst_of_jsonEntriesHaveKey_false hNotDupF
              split at h
              · split at h
                · cases h
                · rename_i v1 cs4 pos4 hV1
                  obtain ⟨hV1U, hV1D⟩ := ihVal _ _ remDepth v1 cs4 pos4 hV1
                  have hNd1 : (((key, v1) :: acc).map Prod.fst).Nodup :=
                    List.nodup_cons.mpr ⟨hKeyNotMem, hAccNd⟩
                  split at h
                  · cases h
                    refine ⟨⟨?_, uniqueKeysEntries_reverse ⟨hV1U, hAccU⟩⟩, ?_⟩
                    · rw [List.map_reverse]
                      exact List.pairwise_reverse.mpr (hNd1.imp (fun hne => Ne.symm hne))
                    · simp only [JsonValue.depth, depthEntries_reverse, JsonValue.depthEntries]
                      omega
                  · exact ihObj _ _ remDepth ((key, v1) :: acc) v rest pos' hNd1 ⟨hV1U, hAccU⟩
                      (by simp only [JsonValue.depthEntries]; omega) h
                  · cases h
                  · cases h
              · cases h
              · cases h
        · cases h
        · cases h

theorem parseJson_uniqueKeys (input : String) (maxDepth : Nat) (v : JsonValue)
    (h : parseJson input maxDepth = .ok v) : v.UniqueKeys := by
  unfold parseJson at h
  dsimp only at h
  split at h
  · cases h
  · rename_i v1 rest pos hVal
    split at h
    · cases h
      exact (parseJson_invariants_aux _).1 _ _ maxDepth v rest pos hVal |>.1
    · cases h

theorem parseJson_depth_le (input : String) (maxDepth : Nat) (v : JsonValue)
    (h : parseJson input maxDepth = .ok v) : v.depth ≤ maxDepth := by
  unfold parseJson at h
  dsimp only at h
  split at h
  · cases h
  · rename_i v1 rest pos hVal
    split at h
    · cases h
      exact (parseJson_invariants_aux _).1 _ _ maxDepth v rest pos hVal |>.2
    · cases h

private theorem yamlUniqueKeysList_append :
    ∀ {xs ys : List YamlValue},
      YamlValue.UniqueKeysList xs → YamlValue.UniqueKeysList ys →
      YamlValue.UniqueKeysList (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, yamlUniqueKeysList_append hxs hy⟩

private theorem yamlUniqueKeysList_reverse :
    ∀ {xs : List YamlValue}, YamlValue.UniqueKeysList xs → YamlValue.UniqueKeysList xs.reverse
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => by
      rw [List.reverse_cons]
      exact yamlUniqueKeysList_append (yamlUniqueKeysList_reverse hxs) ⟨hx, trivial⟩

private theorem yamlUniqueKeysEntries_append :
    ∀ {xs ys : List (String × YamlValue)},
      YamlValue.UniqueKeysEntries xs → YamlValue.UniqueKeysEntries ys →
      YamlValue.UniqueKeysEntries (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, yamlUniqueKeysEntries_append hxs hy⟩

private theorem yamlUniqueKeysEntries_reverse :
    ∀ {xs : List (String × YamlValue)},
      YamlValue.UniqueKeysEntries xs → YamlValue.UniqueKeysEntries xs.reverse
  | [], _ => trivial
  | _ :: _, ⟨hx, hxs⟩ => by
      rw [List.reverse_cons]
      exact yamlUniqueKeysEntries_append (yamlUniqueKeysEntries_reverse hxs) ⟨hx, trivial⟩

private theorem yamlDepthList_append :
    ∀ (xs ys : List YamlValue),
      YamlValue.depthList (xs ++ ys) = max (YamlValue.depthList xs) (YamlValue.depthList ys)
  | [], ys => by simp [YamlValue.depthList]
  | x :: xs, ys => by
      simp [YamlValue.depthList, yamlDepthList_append xs ys, Nat.max_assoc]

private theorem yamlDepthList_reverse :
    ∀ (xs : List YamlValue), YamlValue.depthList xs.reverse = YamlValue.depthList xs
  | [] => rfl
  | x :: xs => by
      rw [List.reverse_cons, yamlDepthList_append, yamlDepthList_reverse xs]
      simp [YamlValue.depthList, Nat.max_comm]

private theorem yamlDepthEntries_append :
    ∀ (xs ys : List (String × YamlValue)),
      YamlValue.depthEntries (xs ++ ys) = max (YamlValue.depthEntries xs) (YamlValue.depthEntries ys)
  | [], ys => by simp [YamlValue.depthEntries]
  | (_, v) :: xs, ys => by
      simp [YamlValue.depthEntries, yamlDepthEntries_append xs ys, Nat.max_assoc]

private theorem yamlDepthEntries_reverse :
    ∀ (xs : List (String × YamlValue)), YamlValue.depthEntries xs.reverse = YamlValue.depthEntries xs
  | [] => rfl
  | (_, v) :: xs => by
      rw [List.reverse_cons, yamlDepthEntries_append, yamlDepthEntries_reverse xs]
      simp [YamlValue.depthEntries, Nat.max_comm]

private theorem not_mem_map_fst_of_yamlEntriesHaveKey_false {acc : List (String × YamlValue)} {k : String}
    (h : yamlEntriesHaveKey acc k = false) : k ∉ acc.map Prod.fst := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨p, hp, hpk⟩ := hmem
  unfold yamlEntriesHaveKey at h
  rw [List.any_eq_false] at h
  have hne := h p hp
  simp [hpk] at hne

private theorem parseYamlInlineScalar_scalar (cs : List Char) (lineNum col : Nat) (v : YamlValue)
    (h : parseYamlInlineScalar cs lineNum col = .ok v) :
    v.UniqueKeys ∧ v.depth = 0 := by
  unfold parseYamlInlineScalar at h
  split at h
  · cases h; exact ⟨trivial, rfl⟩
  · cases h; exact ⟨trivial, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨trivial, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨trivial, rfl⟩
  · unfold decodeYamlPlainScalar at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact ⟨trivial, rfl⟩
          · split at h
            · cases h; exact ⟨trivial, rfl⟩
            · split at h
              · cases h; exact ⟨trivial, rfl⟩
              · split at h
                · cases h; exact ⟨trivial, rfl⟩
                · cases h; exact ⟨trivial, rfl⟩

private theorem parseYamlBlockScalar_scalar (hdr : YamlBlockHeader) (parentIndent : Option Nat)
    (lines : List YamlLine) (v : YamlValue) (rest : List YamlLine)
    (h : parseYamlBlockScalar hdr parentIndent lines = .ok (v, rest)) :
    v.UniqueKeys ∧ v.depth = 0 := by
  unfold parseYamlBlockScalar at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨trivial, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨trivial, rfl⟩
      · cases h; exact ⟨trivial, rfl⟩

private theorem parseYaml_invariants_aux :
    ∀ (fuel : Nat),
      (∀ (lines : List YamlLine) (remDepth : Nat) (v : YamlValue) (rest : List YamlLine),
        parseYamlBlockNode lines remDepth fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth) ∧
      (∀ (lines : List YamlLine) (mapIndent remDepth : Nat) (acc : List (String × YamlValue))
        (v : YamlValue) (rest : List YamlLine),
        (acc.map Prod.fst).Nodup →
        YamlValue.UniqueKeysEntries acc →
        YamlValue.depthEntries acc ≤ remDepth →
        parseYamlMappingLoop lines mapIndent remDepth acc fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth + 1) ∧
      (∀ (keyLine keyIndent valCol : Nat) (valChars : List Char) (restLines : List YamlLine)
        (remDepth : Nat) (v : YamlValue) (rest : List YamlLine),
        parseYamlMappingValue keyLine keyIndent valCol valChars restLines remDepth fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth) ∧
      (∀ (keyIndent : Nat) (restLines : List YamlLine) (remDepth : Nat)
        (v : YamlValue) (rest : List YamlLine),
        parseYamlNestedAfterKey keyIndent restLines remDepth fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth) ∧
      (∀ (lines : List YamlLine) (seqIndent remDepth : Nat) (allowSibling : Bool)
        (acc : List YamlValue) (v : YamlValue) (rest : List YamlLine),
        YamlValue.UniqueKeysList acc →
        YamlValue.depthList acc ≤ remDepth →
        parseYamlSequenceLoop lines seqIndent remDepth allowSibling acc fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth + 1) ∧
      (∀ (lineNum seqIndent : Nat) (afterDash : List Char) (restLines : List YamlLine)
        (remDepth : Nat) (v : YamlValue) (rest : List YamlLine),
        parseYamlInlineItem lineNum seqIndent afterDash restLines remDepth fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth) ∧
      (∀ (seqIndent : Nat) (restLines : List YamlLine) (remDepth : Nat)
        (v : YamlValue) (rest : List YamlLine),
        parseYamlNestedAfterDash seqIndent restLines remDepth fuel = .ok (v, rest) →
        v.UniqueKeys ∧ v.depth ≤ remDepth)
  | 0 =>
      ⟨fun _ _ _ _ h => by simp [parseYamlBlockNode] at h,
       fun _ _ _ _ _ _ _ _ _ h => by simp [parseYamlMappingLoop] at h,
       fun _ _ _ _ _ _ _ _ h => by simp [parseYamlMappingValue] at h,
       fun _ _ _ _ _ h => by simp [parseYamlNestedAfterKey] at h,
       fun _ _ _ _ _ _ _ _ _ h => by simp [parseYamlSequenceLoop] at h,
       fun _ _ _ _ _ _ _ h => by simp [parseYamlInlineItem] at h,
       fun _ _ _ _ _ h => by simp [parseYamlNestedAfterDash] at h⟩
  | fuel + 1 => by
      obtain ⟨ihNode, ihMap, ihVal, ihAfterKey, ihSeq, ihItem, ihAfterDash⟩ :=
        parseYaml_invariants_aux fuel
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro lines remDepth v rest h
        unfold parseYamlBlockNode at h
        split at h
        · cases h
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · split at h
          · cases h; exact ⟨trivial, Nat.zero_le _⟩
          · cases h
          · split at h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
            · split at h
              · cases remDepth with
                | zero => cases h
                | succ d => exact ihSeq _ _ d false [] v rest trivial (Nat.zero_le _) h
              · split at h
                · split at h
                  · cases h
                  · obtain ⟨hu, hd⟩ := parseYamlBlockScalar_scalar _ _ _ v rest h
                    exact ⟨hu, by omega⟩
                · split at h
                  · cases h
                  · cases remDepth with
                    | zero => cases h
                    | succ d =>
                        dsimp only at h
                        split at h
                        · cases h
                        · rename_i firstVal rest1 hFirst
                          obtain ⟨hFU, hFD⟩ := ihVal _ _ _ _ _ d firstVal rest1 hFirst
                          exact ihMap _ _ d [(_, firstVal)] v rest
                            (List.pairwise_singleton _ _) ⟨hFU, trivial⟩
                            (by simp [YamlValue.depthEntries, hFD]) h
                  · split at h
                    · cases h
                    · rename_i val1 hSc
                      cases h
                      obtain ⟨hu, hd⟩ := parseYamlInlineScalar_scalar _ _ _ v hSc
                      exact ⟨hu, by omega⟩
      · intro lines mapIndent remDepth acc v rest hAccNd hAccU hAccD h
        unfold parseYamlMappingLoop at h
        have hFinish : YamlValue.UniqueKeys (.map acc.reverse) ∧ YamlValue.depth (.map acc.reverse) ≤ remDepth + 1 := by
          refine ⟨⟨?_, yamlUniqueKeysEntries_reverse hAccU⟩, ?_⟩
          · rw [List.map_reverse]
            exact List.pairwise_reverse.mpr (hAccNd.imp (fun hne => Ne.symm hne))
          · simp only [YamlValue.depth, yamlDepthEntries_reverse]
            omega
        split at h
        · cases h
        · cases h; exact hFinish
        · split at h
          · cases h; exact hFinish
          · cases h
          · split at h
            · cases h; exact hFinish
            · split at h
              · cases h
              · split at h
                · cases h; exact hFinish
                · split at h
                  · cases h
                  · cases h
                  · rename_i key valCol valChars _
                    split at h
                    · cases h
                    · rename_i hNotDup
                      have hNotDupF : yamlEntriesHaveKey acc key = false := by
                        cases hdk : yamlEntriesHaveKey acc key
                        · rfl
                        · exact absurd hdk hNotDup
                      have hKeyNotMem : key ∉ acc.map Prod.fst :=
                        not_mem_map_fst_of_yamlEntriesHaveKey_false hNotDupF
                      split at h
                      · cases h
                      · rename_i val1 rest1 hV1
                        obtain ⟨hV1U, hV1D⟩ := ihVal _ _ _ _ _ remDepth val1 rest1 hV1
                        have hNd1 : (((key, val1) :: acc).map Prod.fst).Nodup :=
                          List.nodup_cons.mpr ⟨hKeyNotMem, hAccNd⟩
                        exact ihMap _ _ remDepth ((key, val1) :: acc) v rest hNd1 ⟨hV1U, hAccU⟩
                          (by simp only [YamlValue.depthEntries]; omega) h
      · intro keyLine keyIndent valCol valChars restLines remDepth v rest h
        unfold parseYamlMappingValue at h
        dsimp only at h
        split at h
        · exact ihAfterKey _ _ remDepth v rest h
        · exact ihAfterKey _ _ remDepth v rest h
        · split at h
          · split at h
            · cases h
            · obtain ⟨hu, hd⟩ := parseYamlBlockScalar_scalar _ _ _ v rest h
              exact ⟨hu, by omega⟩
          · split at h
            · cases h
            · rename_i val1 hSc
              cases h
              obtain ⟨hu, hd⟩ := parseYamlInlineScalar_scalar _ _ _ v hSc
              exact ⟨hu, by omega⟩
      · intro keyIndent restLines remDepth v rest h
        unfold parseYamlNestedAfterKey at h
        split at h
        · cases h
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · split at h
          · cases h; exact ⟨trivial, Nat.zero_le _⟩
          · cases h
          · split at h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
            · split at h
              · exact ihNode _ remDepth v rest h
              · split at h
                · cases remDepth with
                  | zero => cases h
                  | succ d => exact ihSeq _ _ d true [] v rest trivial (Nat.zero_le _) h
                · cases h; exact ⟨trivial, Nat.zero_le _⟩
      · intro lines seqIndent remDepth allowSibling acc v rest hAccU hAccD h
        unfold parseYamlSequenceLoop at h
        have hFinish : YamlValue.UniqueKeys (.seq acc.reverse) ∧ YamlValue.depth (.seq acc.reverse) ≤ remDepth + 1 := by
          refine ⟨yamlUniqueKeysList_reverse hAccU, ?_⟩
          simp only [YamlValue.depth, yamlDepthList_reverse]
          omega
        split at h
        · cases h
        · cases h; exact hFinish
        · split at h
          · cases h; exact hFinish
          · cases h
          · split at h
            · cases h; exact hFinish
            · split at h
              · cases h
              · split at h
                · cases h; exact hFinish
                · split at h
                  · dsimp only at h
                    split at h
                    · cases h
                    · rename_i itemVal rest1 hIt
                      obtain ⟨hItU, hItD⟩ := ihItem _ _ _ _ remDepth itemVal rest1 hIt
                      exact ihSeq _ _ remDepth allowSibling (itemVal :: acc) v rest ⟨hItU, hAccU⟩
                        (by simp only [YamlValue.depthList]; omega) h
                  · split at h
                    · cases h; exact hFinish
                    · cases h
      · intro lineNum seqIndent afterDash restLines remDepth v rest h
        unfold parseYamlInlineItem at h
        split at h
        · exact ihAfterDash _ _ remDepth v rest h
        · cases h
        · dsimp only at h
          split at h
          · exact ihAfterDash _ _ remDepth v rest h
          · cases h
          · exact ihAfterDash _ _ remDepth v rest h
          · split at h
            · cases remDepth with
              | zero => cases h
              | succ d =>
                  dsimp only at h
                  split at h
                  · cases h
                  · rename_i firstItem rest1 hFirst
                    obtain ⟨hFU, hFD⟩ := ihItem _ _ _ _ d firstItem rest1 hFirst
                    exact ihSeq _ _ d false [firstItem] v rest ⟨hFU, trivial⟩
                      (by simp [YamlValue.depthList, hFD]) h
            · split at h
              · split at h
                · cases h
                · obtain ⟨hu, hd⟩ := parseYamlBlockScalar_scalar _ _ _ v rest h
                  exact ⟨hu, by omega⟩
              · split at h
                · cases h
                · cases remDepth with
                  | zero => cases h
                  | succ d =>
                      dsimp only at h
                      split at h
                      · cases h
                      · rename_i firstVal rest1 hFirst
                        obtain ⟨hFU, hFD⟩ := ihVal _ _ _ _ _ d firstVal rest1 hFirst
                        exact ihMap _ _ d [(_, firstVal)] v rest
                          (List.pairwise_singleton _ _) ⟨hFU, trivial⟩
                          (by simp [YamlValue.depthEntries, hFD]) h
                · split at h
                  · cases h
                  · rename_i val1 hSc
                    cases h
                    obtain ⟨hu, hd⟩ := parseYamlInlineScalar_scalar _ _ _ v hSc
                    exact ⟨hu, by omega⟩
        · cases h
      · intro seqIndent restLines remDepth v rest h
        unfold parseYamlNestedAfterDash at h
        split at h
        · cases h
        · cases h; exact ⟨trivial, Nat.zero_le _⟩
        · split at h
          · cases h; exact ⟨trivial, Nat.zero_le _⟩
          · cases h
          · split at h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
            · split at h
              · exact ihNode _ remDepth v rest h
              · cases h; exact ⟨trivial, Nat.zero_le _⟩

theorem parseYaml_uniqueKeys_and_depth (input : String) (maxDepth : Nat) (v : YamlValue)
    (h : parseYaml input maxDepth = .ok v) : v.UniqueKeys ∧ v.depth ≤ maxDepth := by
  unfold parseYaml at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact ⟨trivial, Nat.zero_le _⟩
  · split at h
    · cases h; exact ⟨trivial, Nat.zero_le _⟩
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; exact ⟨trivial, Nat.zero_le _⟩
          · cases h
      · split at h
        · split at h
          · split at h
            · cases h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
            · split at h
              · cases h; exact ⟨trivial, Nat.zero_le _⟩
              · cases h
              · split at h
                · cases h
                · split at h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · cases h; exact ⟨trivial, Nat.zero_le _⟩
                      · cases h
                  · split at h
                    · cases h
                    · rename_i val1 trailing hNode
                      split at h
                      · cases h
                      · cases h
                        exact (parseYaml_invariants_aux _).1 _ maxDepth v trailing hNode
          · split at h
            · cases h
            · cases h; exact ⟨trivial, Nat.zero_le _⟩
            · split at h
              · cases h; exact ⟨trivial, Nat.zero_le _⟩
              · cases h
              · split at h
                · cases h
                · split at h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · cases h; exact ⟨trivial, Nat.zero_le _⟩
                      · cases h
                  · split at h
                    · cases h
                    · rename_i val1 trailing hNode
                      split at h
                      · cases h
                      · cases h
                        exact (parseYaml_invariants_aux _).1 _ maxDepth v trailing hNode
          · split at h
            · split at h
              · cases h
              · split at h
                · cases h
                · rename_i val1 trailing hSc
                  split at h
                  · cases h
                  · cases h
                    obtain ⟨hu, hd⟩ := parseYamlBlockScalar_scalar _ _ _ v trailing hSc
                    exact ⟨hu, by omega⟩
            · split at h
              · cases h
              · rename_i val1 hSc
                split at h
                · cases h
                · cases h
                  obtain ⟨hu, hd⟩ := parseYamlInlineScalar_scalar _ _ _ v hSc
                  exact ⟨hu, by omega⟩
        · split at h
          · cases h
          · rename_i val1 trailing hNode
            split at h
            · cases h
            · cases h
              exact (parseYaml_invariants_aux _).1 _ maxDepth v trailing hNode

theorem parseYaml_uniqueKeys (input : String) (maxDepth : Nat) (v : YamlValue)
    (h : parseYaml input maxDepth = .ok v) : v.UniqueKeys :=
  (parseYaml_uniqueKeys_and_depth input maxDepth v h).1

theorem parseYaml_depth_le (input : String) (maxDepth : Nat) (v : YamlValue)
    (h : parseYaml input maxDepth = .ok v) : v.depth ≤ maxDepth :=
  (parseYaml_uniqueKeys_and_depth input maxDepth v h).2

def jsonErrorReason? (r : Except JsonParseError JsonValue) : Option JsonParseErrorReason :=
  match r with
  | .ok _ => none
  | .error e => some e.reason

def yamlErrorReason? (r : Except YamlParseError YamlValue) : Option YamlParseErrorReason :=
  match r with
  | .ok _ => none
  | .error e => some e.reason

theorem json_rejects_duplicate_key_flat :
    jsonErrorReason? (parseJson "{\"a\":1,\"a\":2}") = some (.duplicateKey "a") := rfl

theorem json_rejects_duplicate_key_nested :
    jsonErrorReason? (parseJson "{\"outer\":{\"k\":true,\"k\":false}}") = some (.duplicateKey "k") := rfl

theorem json_accepts_same_key_in_nested_scope :
    parseJson "{\"a\":{\"a\":1}}" = .ok (.obj [("a", .obj [("a", JsonValue.ofInt 1)])]) := rfl

theorem json_rejects_trailing_garbage_scalar :
    jsonErrorReason? (parseJson "true false") = some (.trailingContent 'f') := rfl

theorem json_rejects_trailing_garbage_number :
    jsonErrorReason? (parseJson "42x") = some (.trailingContent 'x') := rfl

theorem json_rejects_trailing_garbage_container :
    jsonErrorReason? (parseJson "{} []") = some (.trailingContent '[') := rfl

theorem json_rejects_unescaped_newline :
    jsonErrorReason? (parseJson "\"a\nb\"") = some (.unescapedControlChar 10) := rfl

theorem json_rejects_unescaped_tab :
    jsonErrorReason? (parseJson "\"a\tb\"") = some (.unescapedControlChar 9) := rfl

theorem json_rejects_unescaped_nul :
    jsonErrorReason? (parseJson ("\"" ++ String.ofList [Char.ofNat 0] ++ "\"")) =
      some (.unescapedControlChar 0) := rfl

theorem json_rejects_unescaped_unit_separator :
    jsonErrorReason? (parseJson ("\"" ++ String.ofList [Char.ofNat 0x1F] ++ "\"")) =
      some (.unescapedControlChar 0x1F) := rfl

theorem json_rejects_lone_high_surrogate :
    jsonErrorReason? (parseJson "\"\\uD800\"") = some (.invalidSurrogate 0xD800) := rfl

theorem json_rejects_lone_low_surrogate :
    jsonErrorReason? (parseJson "\"\\uDC00\"") = some (.invalidSurrogate 0xDC00) := rfl

theorem json_rejects_high_surrogate_followed_by_bmp :
    jsonErrorReason? (parseJson "\"\\uD800\\u0041\"") = some (.invalidSurrogate 0x0041) := rfl

theorem json_rejects_high_surrogate_followed_by_plain :
    jsonErrorReason? (parseJson "\"\\uD800a\"") = some (.invalidSurrogate 0xD800) := rfl

theorem json_rejects_invalid_escape :
    jsonErrorReason? (parseJson "\"\\x41\"") = some (.invalidEscape 'x') := rfl

theorem json_rejects_short_hex_escape :
    jsonErrorReason? (parseJson "\"\\u123\"") = some .invalidHexEscape := rfl

theorem json_accepts_valid_surrogate_pair :
    parseJson "\"\\uD83D\\uDE00\"" = .ok (.str (String.ofList [Char.ofNat 0x1F600])) := rfl

theorem json_rejects_leading_zero :
    jsonErrorReason? (parseJson "01") = some .invalidNumber := rfl

theorem json_rejects_negative_leading_zero :
    jsonErrorReason? (parseJson "-01") = some .invalidNumber := rfl

theorem json_rejects_double_zero :
    jsonErrorReason? (parseJson "00") = some .invalidNumber := rfl

theorem json_rejects_plus_number :
    jsonErrorReason? (parseJson "+1") = some (.unexpectedChar '+') := rfl

theorem json_rejects_trailing_decimal :
    jsonErrorReason? (parseJson "1.") = some .invalidNumber := rfl

theorem json_rejects_leading_decimal :
    jsonErrorReason? (parseJson ".5") = some (.unexpectedChar '.') := rfl

theorem json_rejects_incomplete_exponent :
    jsonErrorReason? (parseJson "1e+") = some .invalidNumber := rfl

theorem json_rejects_bare_minus :
    jsonErrorReason? (parseJson "-") = some .invalidNumber := rfl

theorem json_rejects_depth_overflow_array :
    jsonErrorReason? (parseJson "[[1]]" 1) = some .maxDepthExceeded := rfl

theorem json_rejects_depth_overflow_object :
    jsonErrorReason? (parseJson "{\"a\":{}}" 1) = some .maxDepthExceeded := rfl

theorem json_roundtrip_nested_witness :
    let sample : JsonValue :=
      .obj
        [ ("null", .null),
          ("flag", .bool true),
          ("neg", JsonValue.ofInt (-42)),
          ("exp", .num { mantissa := 125, exponent := -2 }),
          ("text", .str ("line1\nline2\t\"q\"\\s" ++ String.ofList [Char.ofNat 0])),
          ("items", .arr [.bool false, JsonValue.ofNat 0, .obj [("k", .str "v")]]) ]
    parseJson (renderJson sample) = .ok sample := by
  intro sample
  apply parseJson_renderJson sample 128
  · refine ⟨by decide, trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩
  · decide

theorem json_accessors_witness :
    let obj : JsonValue :=
      .obj
        [ ("name", .str "vandv"),
          ("count", JsonValue.ofNat 3),
          ("delta", JsonValue.ofInt (-5)),
          ("ok", .bool true),
          ("tags", .arr [.str "core"]) ]
    (obj.getField? "name").bind JsonValue.asString? = some "vandv" ∧
    (obj.getField? "count").bind JsonValue.asNat? = some 3 ∧
    (obj.getField? "delta").bind JsonValue.asNat? = none ∧
    (obj.getField? "delta").bind JsonValue.asInt? = some (-5) ∧
    (obj.getField? "ok").bind JsonValue.asBool? = some true ∧
    (obj.getField? "tags").bind JsonValue.asArray? = some [.str "core"] ∧
    (obj.rejectUnknownKeys ["name", "count", "delta", "ok", "tags"]).isOk = true ∧
    (obj.rejectUnknownKeys ["name"]).isOk = false := by
  decide

theorem yaml_rejects_anchor_value :
    yamlErrorReason? (parseYaml "a: &anc 1") = some .anchorNotAllowed := rfl

theorem yaml_rejects_anchor_nested :
    yamlErrorReason? (parseYaml "a: &anc\n  b: 1") = some .anchorNotAllowed := rfl

theorem yaml_rejects_anchor_sequence :
    yamlErrorReason? (parseYaml "- &anc item") = some .anchorNotAllowed := rfl

theorem yaml_rejects_alias_value :
    yamlErrorReason? (parseYaml "a: *ref") = some .aliasNotAllowed := rfl

theorem yaml_rejects_alias_sequence :
    yamlErrorReason? (parseYaml "- *ref") = some .aliasNotAllowed := rfl

theorem yaml_rejects_alias_key :
    yamlErrorReason? (parseYaml "*ref: 1") = some .aliasNotAllowed := rfl

theorem yaml_rejects_merge_key :
    yamlErrorReason? (parseYaml "base:\n  a: 1\n<<: base") = some .mergeKeyNotAllowed := rfl

theorem yaml_rejects_merge_key_alias :
    yamlErrorReason? (parseYaml "<<: *base") = some .mergeKeyNotAllowed := rfl

theorem yaml_rejects_custom_tag :
    yamlErrorReason? (parseYaml "a: !custom 1") = some .tagNotAllowed := rfl

theorem yaml_rejects_builtin_tag :
    yamlErrorReason? (parseYaml "a: !!str 123") = some .tagNotAllowed := rfl

theorem yaml_rejects_tag_sequence :
    yamlErrorReason? (parseYaml "- !tag x") = some .tagNotAllowed := rfl

theorem yaml_rejects_duplicate_key :
    yamlErrorReason? (parseYaml "a: 1\na: 2") = some (.duplicateKey "a") := rfl

theorem yaml_rejects_duplicate_key_quoted :
    yamlErrorReason? (parseYaml "a: 1\n\"a\": 2") = some (.duplicateKey "a") := rfl

theorem yaml_rejects_duplicate_key_in_seq_map :
    yamlErrorReason? (parseYaml "items:\n  - path: a\n    path: b") = some (.duplicateKey "path") := rfl

theorem yaml_rejects_tab_indentation_nested :
    yamlErrorReason? (parseYaml "a:\n\tb: 1") = some .tabIndentation := rfl

theorem yaml_rejects_tab_indentation_root :
    yamlErrorReason? (parseYaml "\ta: 1") = some .tabIndentation := rfl

theorem yaml_rejects_tab_after_dash :
    yamlErrorReason? (parseYaml "-\ta") = some .tabIndentation := rfl

theorem yaml_rejects_flow_empty_map :
    yamlErrorReason? (parseYaml "a: {}") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_empty_seq :
    yamlErrorReason? (parseYaml "a: []") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_map :
    yamlErrorReason? (parseYaml "a: {b: 1}") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_seq :
    yamlErrorReason? (parseYaml "a: [1, 2]") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_root_map :
    yamlErrorReason? (parseYaml "{a: 1}") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_root_seq :
    yamlErrorReason? (parseYaml "[1, 2]") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_flow_in_seq :
    yamlErrorReason? (parseYaml "- [a, b]") = some .flowSyntaxNotAllowed := rfl

theorem yaml_rejects_multi_doc_second_header :
    yamlErrorReason? (parseYaml "---\na: 1\n---\nb: 2") = some .multiDocument := rfl

theorem yaml_rejects_multi_doc_mid_stream :
    yamlErrorReason? (parseYaml "a: 1\n---\nb: 2") = some .multiDocument := rfl

theorem yaml_rejects_multi_doc_after_end_marker :
    yamlErrorReason? (parseYaml "---\na: 1\n...\nb: 2") = some .multiDocument := rfl

theorem yaml_rejects_multi_doc_consecutive_headers :
    yamlErrorReason? (parseYaml "---\n---\n") = some .multiDocument := rfl

theorem yaml_rejects_unclosed_double_quote :
    yamlErrorReason? (parseYaml "a: \"unterminated") = some .unterminatedQuote := rfl

theorem yaml_rejects_unclosed_single_quote :
    yamlErrorReason? (parseYaml "a: 'unterminated") = some .unterminatedQuote := rfl

theorem yaml_rejects_inconsistent_indentation :
    yamlErrorReason? (parseYaml "a:\n  b: 1\n c: 2") = some .invalidIndentation := rfl

theorem yaml_rejects_over_indented_sibling :
    yamlErrorReason? (parseYaml "a: 1\n  b: 2") = some .invalidIndentation := rfl

theorem yaml_rejects_depth_overflow_map :
    yamlErrorReason? (parseYaml "a:\n  b:\n    c: 1" 2) = some .maxDepthExceeded := rfl

theorem yaml_rejects_depth_overflow_seq :
    yamlErrorReason? (parseYaml "- - a" 1) = some .maxDepthExceeded := rfl

theorem yaml_parses_doc_markers_and_comments :
    parseYaml "# lead\n---\n# body\nkey: value # inline\n...\n# tail\n" =
      .ok (.map [("key", .str "value")]) := rfl

theorem yaml_parses_nested_maps_and_scalars :
    parseYaml "flag: true\noff: false\ncount: 42\ndelta: -7\nempty: null\ntilde: ~\nword: yes\nurl: https://example.com#frag\n" =
      .ok
        (.map
          [ ("flag", .bool true),
            ("off", .bool false),
            ("count", .int 42),
            ("delta", .int (-7)),
            ("empty", .null),
            ("tilde", .null),
            ("word", .str "yes"),
            ("url", .str "https://example.com#frag") ]) := rfl

theorem yaml_parses_list_of_mappings_and_quoted_globs :
    parseYaml
      "review:\n  path_instructions:\n    - path: \"*\"\n      instructions: |\n        check all\n        with [a] and {b}\n    - path: 'src/**'\n      instructions: |-\n        it''s & * ! << ---\n" =
      .ok
        (.map
          [ ("review",
              .map
                [ ("path_instructions",
                    .seq
                      [ .map
                          [ ("path", .str "*"),
                            ("instructions", .str "check all\nwith [a] and {b}\n") ],
                        .map
                          [ ("path", .str "src/**"),
                            ("instructions", .str "it''s & * ! << ---") ] ]) ]) ]) := rfl

theorem yaml_parses_quoted_escapes :
    parseYaml "dq: \"a\\nb\\t\\\"c\\\"\"\nsq: 'it''s [ok] & *'\n" =
      .ok
        (.map
          [ ("dq", .str "a\nb\t\"c\""),
            ("sq", .str "it's [ok] & *") ]) := rfl

theorem yaml_parses_block_scalar_literal_clip_strip_keep :
    parseYaml "clip: |\n  a\n  b\n\nstrip: |-\n  a\n  b\n\nkeep: |+\n  a\n\n" =
      .ok
        (.map
          [ ("clip", .str "a\nb\n"),
            ("strip", .str "a\nb"),
            ("keep", .str "a\n\n") ]) := rfl

theorem yaml_parses_block_scalar_folded_and_explicit_indent :
    parseYaml "fold: >\n  hello\n  world\n\n  next\nstrip_fold: >-\n  one\n  two\nind: |2\n    padded\n  base\n" =
      .ok
        (.map
          [ ("fold", .str "hello world\nnext\n"),
            ("strip_fold", .str "one two"),
            ("ind", .str "  padded\nbase\n") ]) := rfl

theorem yaml_parses_indentless_sequence :
    parseYaml "items:\n- alpha\n- beta\nnext: 1\n" =
      .ok
        (.map
          [ ("items", .seq [.str "alpha", .str "beta"]),
            ("next", .int 1) ]) := rfl

theorem decodeYamlPlainScalar_rejects_seqMarker (cs : List Char) (lineNum col : Nat)
    (hSeq : isYamlSeqMarker cs = true) :
    decodeYamlPlainScalar cs lineNum col =
      .error { pos := { line := lineNum, column := col }, reason := .unexpectedSequenceIndicator } := by
  have hHead : ∃ rest, cs = '-' :: rest := by
    unfold isYamlSeqMarker at hSeq
    split at hSeq
    · cases hSeq
    · split at hSeq
      · exact ⟨[], rfl⟩
      · exact ⟨_ :: _, rfl⟩
      · cases hSeq
  obtain ⟨rest, rfl⟩ := hHead
  have hInd : checkLeadingYamlIndicator ('-' :: rest) lineNum col = .ok () := rfl
  simp [decodeYamlPlainScalar, hInd, hSeq]

theorem yaml_rejects_plain_seq_marker_value :
    yamlErrorReason? (parseYaml "a: - item") = some .unexpectedSequenceIndicator := rfl

theorem yaml_rejects_plain_seq_marker_bare :
    yamlErrorReason? (parseYaml "a: -") = some .unexpectedSequenceIndicator := rfl

theorem yaml_rejects_plain_seq_marker_tab :
    yamlErrorReason? (parseYaml "a: -\titem") = some .unexpectedSequenceIndicator := rfl

theorem yaml_rejects_plain_seq_marker_comment :
    yamlErrorReason? (parseYaml "a: - # comment") = some .unexpectedSequenceIndicator := rfl

theorem yaml_rejects_plain_seq_marker_doc_start :
    yamlErrorReason? (parseYaml "--- - item") = some .unexpectedSequenceIndicator := rfl

theorem yaml_rejects_plain_seq_marker_doc_start_bare :
    yamlErrorReason? (parseYaml "--- -") = some .unexpectedSequenceIndicator := rfl

theorem yaml_parses_plain_leading_dash_non_seq :
    parseYaml "neg: -7\nflag: --flag\nsep: ---\nquoted: \"- item\"\nsingle: '-'\n" =
      .ok
        (.map
          [ ("neg", .int (-7)),
            ("flag", .str "--flag"),
            ("sep", .str "---"),
            ("quoted", .str "- item"),
            ("single", .str "-") ]) := rfl

theorem yaml_parses_doc_start_inline_leading_dash_non_seq :
    parseYaml "--- --flag" = .ok (.str "--flag") ∧
    parseYaml "--- ---" = .ok (.str "---") ∧
    parseYaml "--- -7" = .ok (.int (-7)) := ⟨rfl, rfl, rfl⟩

theorem yaml_accessors_witness :
    let doc : YamlValue :=
      .map
        [ ("mode", .str "strict"),
          ("retries", .int 2),
          ("neg", .int (-1)),
          ("enabled", .bool false),
          ("paths", .seq [.str "src"]) ]
    (doc.getField? "mode").bind YamlValue.asString? = some "strict" ∧
    (doc.getField? "retries").bind YamlValue.asNat? = some 2 ∧
    (doc.getField? "neg").bind YamlValue.asNat? = none ∧
    (doc.getField? "neg").bind YamlValue.asInt? = some (-1) ∧
    (doc.getField? "enabled").bind YamlValue.asBool? = some false ∧
    (doc.getField? "paths").bind YamlValue.asSeq? = some [.str "src"] ∧
    (doc.rejectUnknownKeys ["mode", "retries", "neg", "enabled", "paths"]).isOk = true ∧
    (doc.rejectUnknownKeys ["mode"]).isOk = false := by
  decide

end VandVCore
