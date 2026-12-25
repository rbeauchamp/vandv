module

@[expose] public section

namespace VandVCore

structure JsonPos where
  line : Nat
  column : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

inductive JsonParseErrorReason where
  | unexpectedEof
  | unexpectedChar (c : Char)
  | trailingContent (c : Char)
  | unterminatedString
  | unescapedControlChar (code : Nat)
  | invalidEscape (c : Char)
  | invalidHexEscape
  | invalidSurrogate (code : Nat)
  | invalidNumber
  | duplicateKey (key : String)
  | maxDepthExceeded
  | expectedColon
  | expectedCommaOrBracket
  | expectedCommaOrBrace
  | expectedObjectKey
  deriving @[expose] DecidableEq, @[expose] Repr

structure JsonParseError where
  pos : JsonPos
  reason : JsonParseErrorReason
  deriving @[expose] DecidableEq, @[expose] Repr

def JsonParseErrorReason.describe : JsonParseErrorReason → String
  | .unexpectedEof => "unexpected end of JSON input"
  | .unexpectedChar c => "unexpected character '" ++ String.singleton c ++ "'"
  | .trailingContent c => "unexpected trailing character '" ++ String.singleton c ++ "'"
  | .unterminatedString => "unterminated JSON string"
  | .unescapedControlChar code =>
      "unescaped ASCII control character (code " ++ toString code ++ ")"
  | .invalidEscape c => "invalid JSON escape sequence '\\" ++ String.singleton c ++ "'"
  | .invalidHexEscape => "invalid \\uXXXX hex escape sequence"
  | .invalidSurrogate code => "invalid UTF-16 surrogate code unit (" ++ toString code ++ ")"
  | .invalidNumber => "invalid JSON number"
  | .duplicateKey key => "duplicate JSON object key '" ++ key ++ "'"
  | .maxDepthExceeded => "maximum JSON nesting depth exceeded"
  | .expectedColon => "expected ':' after JSON object key"
  | .expectedCommaOrBracket => "expected ',' or ']' in JSON array"
  | .expectedCommaOrBrace => "expected ',' or '}' in JSON object"
  | .expectedObjectKey => "expected JSON string key in object"

def JsonParseError.format (err : JsonParseError) : String :=
  "line " ++ toString err.pos.line ++ ", column " ++ toString err.pos.column ++ ": " ++ err.reason.describe

instance : ToString JsonParseError where
  toString := JsonParseError.format

structure JsonNumber where
  mantissa : Int
  exponent : Int
  deriving @[expose] DecidableEq, @[expose] Repr

def JsonNumber.ofInt (n : Int) : JsonNumber :=
  { mantissa := n, exponent := 0 }

def JsonNumber.ofNat (n : Nat) : JsonNumber :=
  { mantissa := Int.ofNat n, exponent := 0 }

def JsonNumber.toInt? (n : JsonNumber) : Option Int :=
  if n.exponent == 0 then some n.mantissa else none

def JsonNumber.toNat? (n : JsonNumber) : Option Nat :=
  if n.exponent == 0 then
    match n.mantissa with
    | Int.ofNat k => some k
    | Int.negSucc _ => none
  else
    none

inductive JsonValue where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (items : List JsonValue)
  | obj (entries : List (String × JsonValue))

def JsonValue.ofInt (n : Int) : JsonValue :=
  .num (JsonNumber.ofInt n)

def JsonValue.ofNat (n : Nat) : JsonValue :=
  .num (JsonNumber.ofNat n)

mutual
  def JsonValue.beq : JsonValue → JsonValue → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .num a, .num b => a == b
    | .str a, .str b => a == b
    | .arr a, .arr b => JsonValue.beqList a b
    | .obj a, .obj b => JsonValue.beqEntries a b
    | _, _ => false

  def JsonValue.beqList : List JsonValue → List JsonValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => JsonValue.beq x y && JsonValue.beqList xs ys
    | _, _ => false

  def JsonValue.beqEntries : List (String × JsonValue) → List (String × JsonValue) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys =>
        k1 == k2 && JsonValue.beq v1 v2 && JsonValue.beqEntries xs ys
    | _, _ => false
end

instance : BEq JsonValue where
  beq := JsonValue.beq

mutual
  theorem JsonValue.beq_refl : ∀ v : JsonValue, JsonValue.beq v v = true
    | .null => rfl
    | .bool b => by simp [JsonValue.beq]
    | .num n => by simp [JsonValue.beq]
    | .str s => by simp [JsonValue.beq]
    | .arr items => JsonValue.beqList_refl items
    | .obj entries => JsonValue.beqEntries_refl entries

  theorem JsonValue.beqList_refl : ∀ xs : List JsonValue, JsonValue.beqList xs xs = true
    | [] => rfl
    | x :: xs => by
        simp [JsonValue.beqList, JsonValue.beq_refl x, JsonValue.beqList_refl xs]

  theorem JsonValue.beqEntries_refl :
      ∀ xs : List (String × JsonValue), JsonValue.beqEntries xs xs = true
    | [] => rfl
    | (k, v) :: xs => by
        simp [JsonValue.beqEntries, JsonValue.beq_refl v, JsonValue.beqEntries_refl xs]
end

mutual
  theorem JsonValue.eq_of_beq : ∀ {a b : JsonValue}, JsonValue.beq a b = true → a = b
    | .null, .null, _ => rfl
    | .bool a, .bool b, h => by
        simp [JsonValue.beq] at h
        rw [h]
    | .num a, .num b, h => by
        simp [JsonValue.beq] at h
        rw [h]
    | .str a, .str b, h => by
        simp [JsonValue.beq] at h
        rw [h]
    | .arr a, .arr b, h => by
        rw [JsonValue.eq_of_beqList h]
    | .obj a, .obj b, h => by
        rw [JsonValue.eq_of_beqEntries h]
    | .null, .bool _, h => by simp [JsonValue.beq] at h
    | .null, .num _, h => by simp [JsonValue.beq] at h
    | .null, .str _, h => by simp [JsonValue.beq] at h
    | .null, .arr _, h => by simp [JsonValue.beq] at h
    | .null, .obj _, h => by simp [JsonValue.beq] at h
    | .bool _, .null, h => by simp [JsonValue.beq] at h
    | .bool _, .num _, h => by simp [JsonValue.beq] at h
    | .bool _, .str _, h => by simp [JsonValue.beq] at h
    | .bool _, .arr _, h => by simp [JsonValue.beq] at h
    | .bool _, .obj _, h => by simp [JsonValue.beq] at h
    | .num _, .null, h => by simp [JsonValue.beq] at h
    | .num _, .bool _, h => by simp [JsonValue.beq] at h
    | .num _, .str _, h => by simp [JsonValue.beq] at h
    | .num _, .arr _, h => by simp [JsonValue.beq] at h
    | .num _, .obj _, h => by simp [JsonValue.beq] at h
    | .str _, .null, h => by simp [JsonValue.beq] at h
    | .str _, .bool _, h => by simp [JsonValue.beq] at h
    | .str _, .num _, h => by simp [JsonValue.beq] at h
    | .str _, .arr _, h => by simp [JsonValue.beq] at h
    | .str _, .obj _, h => by simp [JsonValue.beq] at h
    | .arr _, .null, h => by simp [JsonValue.beq] at h
    | .arr _, .bool _, h => by simp [JsonValue.beq] at h
    | .arr _, .num _, h => by simp [JsonValue.beq] at h
    | .arr _, .str _, h => by simp [JsonValue.beq] at h
    | .arr _, .obj _, h => by simp [JsonValue.beq] at h
    | .obj _, .null, h => by simp [JsonValue.beq] at h
    | .obj _, .bool _, h => by simp [JsonValue.beq] at h
    | .obj _, .num _, h => by simp [JsonValue.beq] at h
    | .obj _, .str _, h => by simp [JsonValue.beq] at h
    | .obj _, .arr _, h => by simp [JsonValue.beq] at h

  theorem JsonValue.eq_of_beqList :
      ∀ {a b : List JsonValue}, JsonValue.beqList a b = true → a = b
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp [JsonValue.beqList] at h
        rw [JsonValue.eq_of_beq h.1, JsonValue.eq_of_beqList h.2]
    | [], _ :: _, h => by simp [JsonValue.beqList] at h
    | _ :: _, [], h => by simp [JsonValue.beqList] at h

  theorem JsonValue.eq_of_beqEntries :
      ∀ {a b : List (String × JsonValue)}, JsonValue.beqEntries a b = true → a = b
    | [], [], _ => rfl
    | (k1, v1) :: xs, (k2, v2) :: ys, h => by
        simp [JsonValue.beqEntries] at h
        rw [h.1.1, JsonValue.eq_of_beq h.1.2, JsonValue.eq_of_beqEntries h.2]
    | [], _ :: _, h => by simp [JsonValue.beqEntries] at h
    | _ :: _, [], h => by simp [JsonValue.beqEntries] at h
end

instance : LawfulBEq JsonValue where
  eq_of_beq := JsonValue.eq_of_beq
  rfl := JsonValue.beq_refl _

instance : DecidableEq JsonValue := fun a b =>
  if h : JsonValue.beq a b = true then
    isTrue (JsonValue.eq_of_beq h)
  else
    isFalse (fun hab => h (hab ▸ JsonValue.beq_refl a))

mutual
  def JsonValue.reprAux : JsonValue → String
    | .null => "JsonValue.null"
    | .bool b => "JsonValue.bool " ++ reprStr b
    | .num n => "JsonValue.num (" ++ reprStr n ++ ")"
    | .str s => "JsonValue.str " ++ reprStr s
    | .arr items => "JsonValue.arr [" ++ String.intercalate ", " (JsonValue.reprList items) ++ "]"
    | .obj entries =>
        "JsonValue.obj [" ++ String.intercalate ", " (JsonValue.reprEntries entries) ++ "]"

  def JsonValue.reprList : List JsonValue → List String
    | [] => []
    | x :: xs => JsonValue.reprAux x :: JsonValue.reprList xs

  def JsonValue.reprEntries : List (String × JsonValue) → List String
    | [] => []
    | (k, v) :: xs => ("(" ++ reprStr k ++ ", " ++ JsonValue.reprAux v ++ ")") :: JsonValue.reprEntries xs
end

instance : Repr JsonValue where
  reprPrec v _ := Std.Format.text (JsonValue.reprAux v)

mutual
  def JsonValue.depth : JsonValue → Nat
    | .null => 0
    | .bool _ => 0
    | .num _ => 0
    | .str _ => 0
    | .arr items => 1 + JsonValue.depthList items
    | .obj entries => 1 + JsonValue.depthEntries entries

  def JsonValue.depthList : List JsonValue → Nat
    | [] => 0
    | x :: xs => max (JsonValue.depth x) (JsonValue.depthList xs)

  def JsonValue.depthEntries : List (String × JsonValue) → Nat
    | [] => 0
    | (_, v) :: xs => max (JsonValue.depth v) (JsonValue.depthEntries xs)
end

mutual
  def JsonValue.UniqueKeys : JsonValue → Prop
    | .null => True
    | .bool _ => True
    | .num _ => True
    | .str _ => True
    | .arr items => JsonValue.UniqueKeysList items
    | .obj entries => (entries.map Prod.fst).Nodup ∧ JsonValue.UniqueKeysEntries entries

  def JsonValue.UniqueKeysList : List JsonValue → Prop
    | [] => True
    | x :: xs => JsonValue.UniqueKeys x ∧ JsonValue.UniqueKeysList xs

  def JsonValue.UniqueKeysEntries : List (String × JsonValue) → Prop
    | [] => True
    | (_, v) :: xs => JsonValue.UniqueKeys v ∧ JsonValue.UniqueKeysEntries xs
end

def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def asciiDigitVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then
    some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then
    some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then
    some (10 + (c.toNat - 'A'.toNat))
  else
    none

def hexLowerChar (n : Nat) : Char :=
  match n with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ => 'f'

def decDigitChar (d : Nat) : Char :=
  match d with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

def natToDecLoop : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let c := decDigitChar (n % 10)
      if n < 10 then
        c :: acc
      else
        natToDecLoop fuel (n / 10) (c :: acc)

def natToDecChars (n : Nat) : List Char :=
  natToDecLoop (n + 1) n []

def intToDecChars : Int → List Char
  | Int.ofNat n => natToDecChars n
  | Int.negSucc n => '-' :: natToDecChars (n + 1)

def renderJsonNumberChars (n : JsonNumber) : List Char :=
  if n.exponent == 0 then
    intToDecChars n.mantissa
  else
    intToDecChars n.mantissa ++ ('e' :: intToDecChars n.exponent)

def escapeJsonChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == Char.ofNat 0x08 then ['\\', 'b']
  else if c == Char.ofNat 0x0C then ['\\', 'f']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 0x20 then
    ['\\', 'u', '0', '0', hexLowerChar (c.toNat / 16), hexLowerChar (c.toNat % 16)]
  else
    [c]

def escapeJsonChars : List Char → List Char
  | [] => []
  | c :: cs => escapeJsonChar c ++ escapeJsonChars cs

def renderJsonStringChars (s : String) : List Char :=
  '"' :: (escapeJsonChars s.toList ++ ['"'])

mutual
  def renderJsonChars : JsonValue → List Char
    | .null => ['n', 'u', 'l', 'l']
    | .bool true => ['t', 'r', 'u', 'e']
    | .bool false => ['f', 'a', 'l', 's', 'e']
    | .num n => renderJsonNumberChars n
    | .str s => renderJsonStringChars s
    | .arr items => '[' :: (renderJsonListChars items ++ [']'])
    | .obj entries => '{' :: (renderJsonEntriesChars entries ++ ['}'])

  def renderJsonListChars : List JsonValue → List Char
    | [] => []
    | [x] => renderJsonChars x
    | x :: y :: xs => renderJsonChars x ++ (',' :: renderJsonListChars (y :: xs))

  def renderJsonEntriesChars : List (String × JsonValue) → List Char
    | [] => []
    | [(k, v)] => renderJsonStringChars k ++ (':' :: renderJsonChars v)
    | (k, v) :: e :: xs =>
        renderJsonStringChars k ++ (':' :: renderJsonChars v) ++
        (',' :: renderJsonEntriesChars (e :: xs))
end

def renderJson (v : JsonValue) : String :=
  String.ofList (renderJsonChars v)

def advanceJsonChar (pos : JsonPos) (c : Char) : JsonPos :=
  if c == '\n' then
    { line := pos.line + 1, column := 1 }
  else
    { line := pos.line, column := pos.column + 1 }

def advanceJsonCols (pos : JsonPos) (n : Nat) : JsonPos :=
  { line := pos.line, column := pos.column + n }

def skipJsonWs : List Char → JsonPos → List Char × JsonPos
  | [], pos => ([], pos)
  | c :: cs, pos =>
      if isJsonWs c then
        skipJsonWs cs (advanceJsonChar pos c)
      else
        (c :: cs, pos)

def parseHex4 (h1 h2 h3 h4 : Char) : Option Nat :=
  match hexDigitVal? h1, hexDigitVal? h2, hexDigitVal? h3, hexDigitVal? h4 with
  | some d1, some d2, some d3, some d4 =>
      some (d1 * 4096 + d2 * 256 + d3 * 16 + d4)
  | _, _, _, _ => none

def parseJsonStringChars :
    List Char → JsonPos → List Char → Except JsonParseError (String × List Char × JsonPos)
  | [], pos, _ => .error { pos, reason := .unterminatedString }
  | '"' :: rest, pos, acc => .ok (String.ofList acc.reverse, rest, advanceJsonCols pos 1)
  | '\\' :: rest, pos, acc =>
      let escPos := advanceJsonCols pos 1
      match rest with
      | [] => .error { pos := escPos, reason := .unterminatedString }
      | '"' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('"' :: acc)
      | '\\' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('\\' :: acc)
      | '/' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('/' :: acc)
      | 'b' :: r => parseJsonStringChars r (advanceJsonCols pos 2) (Char.ofNat 0x08 :: acc)
      | 'f' :: r => parseJsonStringChars r (advanceJsonCols pos 2) (Char.ofNat 0x0C :: acc)
      | 'n' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('\n' :: acc)
      | 'r' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('\r' :: acc)
      | 't' :: r => parseJsonStringChars r (advanceJsonCols pos 2) ('\t' :: acc)
      | 'u' :: h1 :: h2 :: h3 :: h4 :: r =>
          match parseHex4 h1 h2 h3 h4 with
          | none => .error { pos := escPos, reason := .invalidHexEscape }
          | some u1 =>
              let afterU1 := advanceJsonCols pos 6
              if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
                match r with
                | '\\' :: 'u' :: l1 :: l2 :: l3 :: l4 :: r2 =>
                    match parseHex4 l1 l2 l3 l4 with
                    | none => .error { pos := advanceJsonCols afterU1 1, reason := .invalidHexEscape }
                    | some u2 =>
                        if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
                          let cp := 0x10000 + (u1 - 0xD800) * 0x400 + (u2 - 0xDC00)
                          parseJsonStringChars r2 (advanceJsonCols afterU1 6) (Char.ofNat cp :: acc)
                        else
                          .error { pos := afterU1, reason := .invalidSurrogate u2 }
                | _ => .error { pos := pos, reason := .invalidSurrogate u1 }
              else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
                .error { pos := pos, reason := .invalidSurrogate u1 }
              else
                parseJsonStringChars r afterU1 (Char.ofNat u1 :: acc)
      | 'u' :: _ => .error { pos := escPos, reason := .invalidHexEscape }
      | c :: _ => .error { pos := escPos, reason := .invalidEscape c }
  | c :: rest, pos, acc =>
      if c.toNat < 0x20 then
        .error { pos, reason := .unescapedControlChar c.toNat }
      else
        parseJsonStringChars rest (advanceJsonChar pos c) (c :: acc)

def parseDecDigitsLoop : List Char → JsonPos → Nat → Nat → Nat × Nat × List Char × JsonPos
  | [], pos, acc, count => (acc, count, [], pos)
  | c :: cs, pos, acc, count =>
      if isAsciiDigit c then
        parseDecDigitsLoop cs (advanceJsonCols pos 1) (acc * 10 + asciiDigitVal c) (count + 1)
      else
        (acc, count, c :: cs, pos)

def parseJsonExponent (cs : List Char) (pos : JsonPos) :
    Except JsonParseError (Int × List Char × JsonPos) :=
  match cs with
  | 'e' :: rest | 'E' :: rest =>
      let pos1 := advanceJsonCols pos 1
      let (expNeg, cs1, pos2) :=
        match rest with
        | '-' :: r => (true, r, advanceJsonCols pos1 1)
        | '+' :: r => (false, r, advanceJsonCols pos1 1)
        | r => (false, r, pos1)
      match cs1 with
      | d :: r =>
          if isAsciiDigit d then
            let (expMag, _, cs2, pos3) :=
              parseDecDigitsLoop r (advanceJsonCols pos2 1) (asciiDigitVal d) 1
            let expVal : Int := if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag
            .ok (expVal, cs2, pos3)
          else
            .error { pos := pos2, reason := .invalidNumber }
      | [] => .error { pos := pos2, reason := .invalidNumber }
  | _ => .ok (0, cs, pos)

def parseJsonNumber (cs : List Char) (pos : JsonPos) :
    Except JsonParseError (JsonNumber × List Char × JsonPos) :=
  let (neg, cs1, pos1) :=
    match cs with
    | '-' :: r => (true, r, advanceJsonCols pos 1)
    | r => (false, r, pos)
  match cs1 with
  | '0' :: r =>
      match r with
      | d :: _ =>
          if isAsciiDigit d then
            .error { pos := advanceJsonCols pos1 1, reason := .invalidNumber }
          else
            let pos2 := advanceJsonCols pos1 1
            match r with
            | '.' :: fr =>
                let posDot := advanceJsonCols pos2 1
                match fr with
                | fd :: fr2 =>
                    if isAsciiDigit fd then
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
  | d :: r =>
      if '1' ≤ d && d ≤ '9' then
        let (intMag, _, csAfterInt, posAfterInt) :=
          parseDecDigitsLoop r (advanceJsonCols pos1 1) (asciiDigitVal d) 1
        match csAfterInt with
        | '.' :: fr =>
            let posDot := advanceJsonCols posAfterInt 1
            match fr with
            | fd :: fr2 =>
                if isAsciiDigit fd then
                  let (mag, fracCount, csAfterFrac, posAfterFrac) :=
                    parseDecDigitsLoop fr2 (advanceJsonCols posDot 1) (intMag * 10 + asciiDigitVal fd) 1
                  match parseJsonExponent csAfterFrac posAfterFrac with
                  | .error e => .error e
                  | .ok (expVal, csEnd, posEnd) =>
                      let mantissa : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
                      .ok ({ mantissa, exponent := expVal - Int.ofNat fracCount }, csEnd, posEnd)
                else
                  .error { pos := posDot, reason := .invalidNumber }
            | [] => .error { pos := posDot, reason := .invalidNumber }
        | _ =>
            match parseJsonExponent csAfterInt posAfterInt with
            | .error e => .error e
            | .ok (expVal, csEnd, posEnd) =>
                let mantissa : Int := if neg then -(Int.ofNat intMag) else Int.ofNat intMag
                .ok ({ mantissa, exponent := expVal }, csEnd, posEnd)
      else
        .error { pos := pos1, reason := .invalidNumber }
  | [] => .error { pos := pos1, reason := .invalidNumber }

def jsonEntriesHaveKey (entries : List (String × JsonValue)) (key : String) : Bool :=
  entries.any (fun p => p.1 == key)

mutual
  def parseJsonValue (cs : List Char) (pos : JsonPos) (remDepth : Nat) :
      Nat → Except JsonParseError (JsonValue × List Char × JsonPos)
    | 0 => .error { pos, reason := .unexpectedEof }
    | fuel + 1 =>
        let (cs1, pos1) := skipJsonWs cs pos
        match cs1 with
        | [] => .error { pos := pos1, reason := .unexpectedEof }
        | 'n' :: 'u' :: 'l' :: 'l' :: rest =>
            .ok (.null, rest, advanceJsonCols pos1 4)
        | 't' :: 'r' :: 'u' :: 'e' :: rest =>
            .ok (.bool true, rest, advanceJsonCols pos1 4)
        | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest =>
            .ok (.bool false, rest, advanceJsonCols pos1 5)
        | '"' :: rest =>
            match parseJsonStringChars rest (advanceJsonCols pos1 1) [] with
            | .error e => .error e
            | .ok (s, cs2, pos2) => .ok (.str s, cs2, pos2)
        | '[' :: rest =>
            match remDepth with
            | 0 => .error { pos := pos1, reason := .maxDepthExceeded }
            | d + 1 =>
                let (cs2, pos2) := skipJsonWs rest (advanceJsonCols pos1 1)
                match cs2 with
                | ']' :: r => .ok (.arr [], r, advanceJsonCols pos2 1)
                | _ => parseJsonArrayLoop cs2 pos2 d [] fuel
        | '{' :: rest =>
            match remDepth with
            | 0 => .error { pos := pos1, reason := .maxDepthExceeded }
            | d + 1 =>
                let (cs2, pos2) := skipJsonWs rest (advanceJsonCols pos1 1)
                match cs2 with
                | '}' :: r => .ok (.obj [], r, advanceJsonCols pos2 1)
                | _ => parseJsonObjectLoop cs2 pos2 d [] fuel
        | c :: _ =>
            if c == '-' || isAsciiDigit c then
              match parseJsonNumber cs1 pos1 with
              | .error e => .error e
              | .ok (n, cs2, pos2) => .ok (.num n, cs2, pos2)
            else
              .error { pos := pos1, reason := .unexpectedChar c }

  def parseJsonArrayLoop (cs : List Char) (pos : JsonPos) (remDepth : Nat)
      (acc : List JsonValue) :
      Nat → Except JsonParseError (JsonValue × List Char × JsonPos)
    | 0 => .error { pos, reason := .unexpectedEof }
    | fuel + 1 =>
        match parseJsonValue cs pos remDepth fuel with
        | .error e => .error e
        | .ok (v, cs1, pos1) =>
            let acc1 := v :: acc
            let (cs2, pos2) := skipJsonWs cs1 pos1
            match cs2 with
            | ']' :: rest => .ok (.arr acc1.reverse, rest, advanceJsonCols pos2 1)
            | ',' :: rest =>
                parseJsonArrayLoop rest (advanceJsonCols pos2 1) remDepth acc1 fuel
            | [] => .error { pos := pos2, reason := .unexpectedEof }
            | _ :: _ => .error { pos := pos2, reason := .expectedCommaOrBracket }

  def parseJsonObjectLoop (cs : List Char) (pos : JsonPos) (remDepth : Nat)
      (acc : List (String × JsonValue)) :
      Nat → Except JsonParseError (JsonValue × List Char × JsonPos)
    | 0 => .error { pos, reason := .unexpectedEof }
    | fuel + 1 =>
        let (cs1, pos1) := skipJsonWs cs pos
        match cs1 with
        | '"' :: rest =>
            match parseJsonStringChars rest (advanceJsonCols pos1 1) [] with
            | .error e => .error e
            | .ok (key, cs2, pos2) =>
                if jsonEntriesHaveKey acc key then
                  .error { pos := pos1, reason := .duplicateKey key }
                else
                  let (cs3, pos3) := skipJsonWs cs2 pos2
                  match cs3 with
                  | ':' :: restVal =>
                      match parseJsonValue restVal (advanceJsonCols pos3 1) remDepth fuel with
                      | .error e => .error e
                      | .ok (v, cs4, pos4) =>
                          let acc1 := (key, v) :: acc
                          let (cs5, pos5) := skipJsonWs cs4 pos4
                          match cs5 with
                          | '}' :: restObj => .ok (.obj acc1.reverse, restObj, advanceJsonCols pos5 1)
                          | ',' :: restObj =>
                              parseJsonObjectLoop restObj (advanceJsonCols pos5 1) remDepth acc1 fuel
                          | [] => .error { pos := pos5, reason := .unexpectedEof }
                          | _ :: _ => .error { pos := pos5, reason := .expectedCommaOrBrace }
                  | [] => .error { pos := pos3, reason := .unexpectedEof }
                  | _ :: _ => .error { pos := pos3, reason := .expectedColon }
        | [] => .error { pos := pos1, reason := .unexpectedEof }
        | _ :: _ => .error { pos := pos1, reason := .expectedObjectKey }
end

def parseJson (input : String) (maxDepth : Nat := 128) : Except JsonParseError JsonValue :=
  let chars := input.toList
  let initPos : JsonPos := { line := 1, column := 1 }
  let fuel := 2 * chars.length + 2
  match parseJsonValue chars initPos maxDepth fuel with
  | .error e => .error e
  | .ok (v, rest, pos) =>
      let (rest1, pos1) := skipJsonWs rest pos
      match rest1 with
      | [] => .ok v
      | c :: _ => .error { pos := pos1, reason := .trailingContent c }

def JsonValue.isNull : JsonValue → Bool
  | .null => true
  | _ => false

def JsonValue.asString? : JsonValue → Option String
  | .str s => some s
  | _ => none

def JsonValue.asBool? : JsonValue → Option Bool
  | .bool b => some b
  | _ => none

def JsonValue.asNumber? : JsonValue → Option JsonNumber
  | .num n => some n
  | _ => none

def JsonValue.asInt? : JsonValue → Option Int
  | .num n => n.toInt?
  | _ => none

def JsonValue.asNat? : JsonValue → Option Nat
  | .num n => n.toNat?
  | _ => none

def JsonValue.asArray? : JsonValue → Option (List JsonValue)
  | .arr items => some items
  | _ => none

def JsonValue.asObject? : JsonValue → Option (List (String × JsonValue))
  | .obj entries => some entries
  | _ => none

def JsonValue.getField? (v : JsonValue) (key : String) : Option JsonValue :=
  match v with
  | .obj entries => (entries.find? (fun p => p.1 == key)).map Prod.snd
  | _ => none

def firstUnknownJsonKey? (entries : List (String × JsonValue)) (allowed : List String) :
    Option String :=
  (entries.find? (fun p => !allowed.contains p.1)).map Prod.fst

def rejectUnknownJsonKeys (entries : List (String × JsonValue)) (allowed : List String) :
    Except String Unit :=
  match firstUnknownJsonKey? entries allowed with
  | none => .ok ()
  | some k => .error ("unknown JSON key '" ++ k ++ "'")

def JsonValue.rejectUnknownKeys (v : JsonValue) (allowed : List String) :
    Except String (List (String × JsonValue)) :=
  match v with
  | .obj entries =>
      match rejectUnknownJsonKeys entries allowed with
      | .ok () => .ok entries
      | .error msg => .error msg
  | _ => .error "expected JSON object"

end VandVCore
