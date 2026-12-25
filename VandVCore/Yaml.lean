module

@[expose] public section

namespace VandVCore

structure YamlPos where
  line : Nat
  column : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

inductive YamlParseErrorReason where
  | unexpectedEof
  | tabIndentation
  | invalidIndentation
  | anchorNotAllowed
  | aliasNotAllowed
  | mergeKeyNotAllowed
  | tagNotAllowed
  | flowSyntaxNotAllowed
  | directiveNotAllowed
  | explicitKeyNotAllowed
  | multiDocument
  | duplicateKey (key : String)
  | emptyKey
  | unterminatedQuote
  | invalidEscape
  | invalidSurrogate (code : Nat)
  | invalidBlockScalarHeader
  | unexpectedTrailingContent
  | unexpectedColon
  | unexpectedSequenceIndicator
  | expectedMappingEntry
  | expectedSequenceItem
  | maxDepthExceeded
  deriving @[expose] DecidableEq, @[expose] Repr

structure YamlParseError where
  pos : YamlPos
  reason : YamlParseErrorReason
  deriving @[expose] DecidableEq, @[expose] Repr

def YamlParseErrorReason.describe : YamlParseErrorReason → String
  | .unexpectedEof => "unexpected end of YAML input"
  | .tabIndentation => "tab characters are not allowed in YAML indentation"
  | .invalidIndentation => "inconsistent YAML indentation"
  | .anchorNotAllowed => "YAML anchors ('&') are not allowed"
  | .aliasNotAllowed => "YAML aliases ('*') are not allowed"
  | .mergeKeyNotAllowed => "YAML merge keys ('<<') are not allowed"
  | .tagNotAllowed => "YAML tags ('!') are not allowed"
  | .flowSyntaxNotAllowed => "unquoted YAML flow syntax ('{', '}', '[', ']') is not allowed"
  | .directiveNotAllowed => "YAML directives ('%') are not allowed"
  | .explicitKeyNotAllowed => "YAML explicit complex keys ('?') are not allowed"
  | .multiDocument => "multi-document YAML streams are not allowed"
  | .duplicateKey key => "duplicate YAML mapping key '" ++ key ++ "'"
  | .emptyKey => "empty YAML mapping key is not allowed"
  | .unterminatedQuote => "unterminated quoted YAML string"
  | .invalidEscape => "invalid escape sequence in double-quoted YAML string"
  | .invalidSurrogate code => "invalid UTF-16 surrogate code unit (" ++ toString code ++ ")"
  | .invalidBlockScalarHeader => "invalid YAML block scalar header"
  | .unexpectedTrailingContent => "unexpected trailing content on YAML line"
  | .unexpectedColon => "unexpected ': ' inside unquoted YAML plain scalar"
  | .unexpectedSequenceIndicator => "unexpected YAML sequence indicator ('-') in unquoted plain scalar"
  | .expectedMappingEntry => "expected YAML mapping entry ('key: value')"
  | .expectedSequenceItem => "expected YAML sequence item ('- ...')"
  | .maxDepthExceeded => "maximum YAML nesting depth exceeded"

def YamlParseError.format (err : YamlParseError) : String :=
  "line " ++ toString err.pos.line ++ ", column " ++ toString err.pos.column ++ ": " ++ err.reason.describe

instance : ToString YamlParseError where
  toString := YamlParseError.format

inductive YamlValue where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | seq (items : List YamlValue)
  | map (entries : List (String × YamlValue))

mutual
  def YamlValue.beq : YamlValue → YamlValue → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .str a, .str b => a == b
    | .seq a, .seq b => YamlValue.beqList a b
    | .map a, .map b => YamlValue.beqEntries a b
    | _, _ => false

  def YamlValue.beqList : List YamlValue → List YamlValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => YamlValue.beq x y && YamlValue.beqList xs ys
    | _, _ => false

  def YamlValue.beqEntries : List (String × YamlValue) → List (String × YamlValue) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys =>
        k1 == k2 && YamlValue.beq v1 v2 && YamlValue.beqEntries xs ys
    | _, _ => false
end

instance : BEq YamlValue where
  beq := YamlValue.beq

mutual
  theorem YamlValue.beq_refl : ∀ v : YamlValue, YamlValue.beq v v = true
    | .null => rfl
    | .bool b => by simp [YamlValue.beq]
    | .int n => by simp [YamlValue.beq]
    | .str s => by simp [YamlValue.beq]
    | .seq items => YamlValue.beqList_refl items
    | .map entries => YamlValue.beqEntries_refl entries

  theorem YamlValue.beqList_refl : ∀ xs : List YamlValue, YamlValue.beqList xs xs = true
    | [] => rfl
    | x :: xs => by
        simp [YamlValue.beqList, YamlValue.beq_refl x, YamlValue.beqList_refl xs]

  theorem YamlValue.beqEntries_refl :
      ∀ xs : List (String × YamlValue), YamlValue.beqEntries xs xs = true
    | [] => rfl
    | (k, v) :: xs => by
        simp [YamlValue.beqEntries, YamlValue.beq_refl v, YamlValue.beqEntries_refl xs]
end

mutual
  theorem YamlValue.eq_of_beq : ∀ {a b : YamlValue}, YamlValue.beq a b = true → a = b
    | .null, .null, _ => rfl
    | .bool a, .bool b, h => by
        simp [YamlValue.beq] at h
        rw [h]
    | .int a, .int b, h => by
        simp [YamlValue.beq] at h
        rw [h]
    | .str a, .str b, h => by
        simp [YamlValue.beq] at h
        rw [h]
    | .seq a, .seq b, h => by
        rw [YamlValue.eq_of_beqList h]
    | .map a, .map b, h => by
        rw [YamlValue.eq_of_beqEntries h]
    | .null, .bool _, h => by simp [YamlValue.beq] at h
    | .null, .int _, h => by simp [YamlValue.beq] at h
    | .null, .str _, h => by simp [YamlValue.beq] at h
    | .null, .seq _, h => by simp [YamlValue.beq] at h
    | .null, .map _, h => by simp [YamlValue.beq] at h
    | .bool _, .null, h => by simp [YamlValue.beq] at h
    | .bool _, .int _, h => by simp [YamlValue.beq] at h
    | .bool _, .str _, h => by simp [YamlValue.beq] at h
    | .bool _, .seq _, h => by simp [YamlValue.beq] at h
    | .bool _, .map _, h => by simp [YamlValue.beq] at h
    | .int _, .null, h => by simp [YamlValue.beq] at h
    | .int _, .bool _, h => by simp [YamlValue.beq] at h
    | .int _, .str _, h => by simp [YamlValue.beq] at h
    | .int _, .seq _, h => by simp [YamlValue.beq] at h
    | .int _, .map _, h => by simp [YamlValue.beq] at h
    | .str _, .null, h => by simp [YamlValue.beq] at h
    | .str _, .bool _, h => by simp [YamlValue.beq] at h
    | .str _, .int _, h => by simp [YamlValue.beq] at h
    | .str _, .seq _, h => by simp [YamlValue.beq] at h
    | .str _, .map _, h => by simp [YamlValue.beq] at h
    | .seq _, .null, h => by simp [YamlValue.beq] at h
    | .seq _, .bool _, h => by simp [YamlValue.beq] at h
    | .seq _, .int _, h => by simp [YamlValue.beq] at h
    | .seq _, .str _, h => by simp [YamlValue.beq] at h
    | .seq _, .map _, h => by simp [YamlValue.beq] at h
    | .map _, .null, h => by simp [YamlValue.beq] at h
    | .map _, .bool _, h => by simp [YamlValue.beq] at h
    | .map _, .int _, h => by simp [YamlValue.beq] at h
    | .map _, .str _, h => by simp [YamlValue.beq] at h
    | .map _, .seq _, h => by simp [YamlValue.beq] at h

  theorem YamlValue.eq_of_beqList :
      ∀ {a b : List YamlValue}, YamlValue.beqList a b = true → a = b
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp [YamlValue.beqList] at h
        rw [YamlValue.eq_of_beq h.1, YamlValue.eq_of_beqList h.2]
    | [], _ :: _, h => by simp [YamlValue.beqList] at h
    | _ :: _, [], h => by simp [YamlValue.beqList] at h

  theorem YamlValue.eq_of_beqEntries :
      ∀ {a b : List (String × YamlValue)}, YamlValue.beqEntries a b = true → a = b
    | [], [], _ => rfl
    | (k1, v1) :: xs, (k2, v2) :: ys, h => by
        simp [YamlValue.beqEntries] at h
        rw [h.1.1, YamlValue.eq_of_beq h.1.2, YamlValue.eq_of_beqEntries h.2]
    | [], _ :: _, h => by simp [YamlValue.beqEntries] at h
    | _ :: _, [], h => by simp [YamlValue.beqEntries] at h
end

instance : LawfulBEq YamlValue where
  eq_of_beq := YamlValue.eq_of_beq
  rfl := YamlValue.beq_refl _

instance : DecidableEq YamlValue := fun a b =>
  if h : YamlValue.beq a b = true then
    isTrue (YamlValue.eq_of_beq h)
  else
    isFalse (fun hab => h (hab ▸ YamlValue.beq_refl a))

mutual
  def YamlValue.reprAux : YamlValue → String
    | .null => "YamlValue.null"
    | .bool b => "YamlValue.bool " ++ reprStr b
    | .int n => "YamlValue.int " ++ reprStr n
    | .str s => "YamlValue.str " ++ reprStr s
    | .seq items => "YamlValue.seq [" ++ String.intercalate ", " (YamlValue.reprList items) ++ "]"
    | .map entries =>
        "YamlValue.map [" ++ String.intercalate ", " (YamlValue.reprEntries entries) ++ "]"

  def YamlValue.reprList : List YamlValue → List String
    | [] => []
    | x :: xs => YamlValue.reprAux x :: YamlValue.reprList xs

  def YamlValue.reprEntries : List (String × YamlValue) → List String
    | [] => []
    | (k, v) :: xs =>
        ("(" ++ reprStr k ++ ", " ++ YamlValue.reprAux v ++ ")") :: YamlValue.reprEntries xs
end

instance : Repr YamlValue where
  reprPrec v _ := Std.Format.text (YamlValue.reprAux v)

mutual
  def YamlValue.depth : YamlValue → Nat
    | .null => 0
    | .bool _ => 0
    | .int _ => 0
    | .str _ => 0
    | .seq items => 1 + YamlValue.depthList items
    | .map entries => 1 + YamlValue.depthEntries entries

  def YamlValue.depthList : List YamlValue → Nat
    | [] => 0
    | x :: xs => max (YamlValue.depth x) (YamlValue.depthList xs)

  def YamlValue.depthEntries : List (String × YamlValue) → Nat
    | [] => 0
    | (_, v) :: xs => max (YamlValue.depth v) (YamlValue.depthEntries xs)
end

mutual
  def YamlValue.UniqueKeys : YamlValue → Prop
    | .null => True
    | .bool _ => True
    | .int _ => True
    | .str _ => True
    | .seq items => YamlValue.UniqueKeysList items
    | .map entries => (entries.map Prod.fst).Nodup ∧ YamlValue.UniqueKeysEntries entries

  def YamlValue.UniqueKeysList : List YamlValue → Prop
    | [] => True
    | x :: xs => YamlValue.UniqueKeys x ∧ YamlValue.UniqueKeysList xs

  def YamlValue.UniqueKeysEntries : List (String × YamlValue) → Prop
    | [] => True
    | (_, v) :: xs => YamlValue.UniqueKeys v ∧ YamlValue.UniqueKeysEntries xs
end

structure YamlLine where
  lineNum : Nat
  raw : List Char
  deriving @[expose] DecidableEq, @[expose] Repr

def splitYamlLinesLoop : List Char → Nat → List Char → List YamlLine → List YamlLine
  | [], lineNum, cur, acc =>
      match cur with
      | [] => acc.reverse
      | _ => ({ lineNum, raw := cur.reverse } :: acc).reverse
  | '\r' :: '\n' :: rest, lineNum, cur, acc =>
      let acc1 := { lineNum, raw := cur.reverse } :: acc
      match rest with
      | [] => acc1.reverse
      | _ => splitYamlLinesLoop rest (lineNum + 1) [] acc1
  | '\r' :: rest, lineNum, cur, acc =>
      let acc1 := { lineNum, raw := cur.reverse } :: acc
      match rest with
      | [] => acc1.reverse
      | _ => splitYamlLinesLoop rest (lineNum + 1) [] acc1
  | '\n' :: rest, lineNum, cur, acc =>
      let acc1 := { lineNum, raw := cur.reverse } :: acc
      match rest with
      | [] => acc1.reverse
      | _ => splitYamlLinesLoop rest (lineNum + 1) [] acc1
  | c :: rest, lineNum, cur, acc =>
      splitYamlLinesLoop rest lineNum (c :: cur) acc

def splitYamlLines (input : String) : List YamlLine :=
  splitYamlLinesLoop input.toList 1 [] []

inductive YamlIndentResult where
  | blank (spaces : Nat)
  | tab (col : Nat)
  | content (indent : Nat) (rest : List Char)
  deriving @[expose] DecidableEq, @[expose] Repr

def measureYamlIndentLoop : List Char → Nat → YamlIndentResult
  | [], sp => .blank sp
  | ' ' :: rest, sp => measureYamlIndentLoop rest (sp + 1)
  | '\t' :: _, sp => .tab (sp + 1)
  | c :: rest, sp => .content sp (c :: rest)

def measureYamlIndent (cs : List Char) : YamlIndentResult :=
  measureYamlIndentLoop cs 0

def skipYamlBlankAndComments : List YamlLine → Except YamlParseError (List YamlLine)
  | [] => .ok []
  | ln :: rest =>
      match measureYamlIndent ln.raw with
      | .blank _ => skipYamlBlankAndComments rest
      | .tab col => .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
      | .content _ ('#' :: _) => skipYamlBlankAndComments rest
      | .content _ _ => .ok (ln :: rest)

def isYamlSpaceOrTab (c : Char) : Bool :=
  c == ' ' || c == '\t'

def isYamlFlowChar (c : Char) : Bool :=
  c == '{' || c == '}' || c == '[' || c == ']'

def isYamlDocStart (cs : List Char) : Bool :=
  match cs with
  | '-' :: '-' :: '-' :: [] => true
  | '-' :: '-' :: '-' :: c :: _ => isYamlSpaceOrTab c
  | _ => false

def isYamlDocEnd (cs : List Char) : Bool :=
  match cs with
  | '.' :: '.' :: '.' :: [] => true
  | '.' :: '.' :: '.' :: c :: _ => isYamlSpaceOrTab c
  | _ => false

def isYamlSeqMarker (cs : List Char) : Bool :=
  if isYamlDocStart cs then
    false
  else
    match cs with
    | '-' :: [] => true
    | '-' :: c :: _ => isYamlSpaceOrTab c
    | _ => false

def skipSpacesCount : List Char → Nat → Nat × List Char
  | ' ' :: rest, n => skipSpacesCount rest (n + 1)
  | cs, n => (n, cs)

def skipSpacesAndTabsCount : List Char → Nat → Nat × List Char
  | c :: rest, n =>
      if isYamlSpaceOrTab c then
        skipSpacesAndTabsCount rest (n + 1)
      else
        (n, c :: rest)
  | [], n => (n, [])

def trimRightSpacesAndTabs (cs : List Char) : List Char :=
  let rec dropLeading : List Char → List Char
    | c :: rest => if isYamlSpaceOrTab c then dropLeading rest else c :: rest
    | [] => []
  (dropLeading cs.reverse).reverse

def checkYamlTrailingComment (cs : List Char) (lineNum col : Nat) : Except YamlParseError Unit :=
  match cs with
  | [] => .ok ()
  | c :: rest =>
      if isYamlSpaceOrTab c then
        let (sp, after) := skipSpacesAndTabsCount rest 1
        match after with
        | [] => .ok ()
        | '#' :: _ => .ok ()
        | _ :: _ =>
            .error { pos := { line := lineNum, column := col + sp }, reason := .unexpectedTrailingContent }
      else
        .error { pos := { line := lineNum, column := col }, reason := .unexpectedTrailingContent }

def yamlHexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then
    some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then
    some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then
    some (10 + (c.toNat - 'A'.toNat))
  else
    none

def yamlHex2 (h1 h2 : Char) : Option Nat :=
  match yamlHexDigitVal? h1, yamlHexDigitVal? h2 with
  | some d1, some d2 => some (d1 * 16 + d2)
  | _, _ => none

def yamlHex4 (h1 h2 h3 h4 : Char) : Option Nat :=
  match yamlHexDigitVal? h1, yamlHexDigitVal? h2, yamlHexDigitVal? h3, yamlHexDigitVal? h4 with
  | some d1, some d2, some d3, some d4 => some (d1 * 4096 + d2 * 256 + d3 * 16 + d4)
  | _, _, _, _ => none

def yamlHex8 (h1 h2 h3 h4 h5 h6 h7 h8 : Char) : Option Nat :=
  match yamlHex4 h1 h2 h3 h4, yamlHex4 h5 h6 h7 h8 with
  | some hi, some lo => some (hi * 65536 + lo)
  | _, _ => none

def parseYamlSingleQuoted :
    List Char → Nat → Nat → List Char → Except YamlParseError (String × List Char × Nat)
  | [], lineNum, col, _ =>
      .error { pos := { line := lineNum, column := col }, reason := .unterminatedQuote }
  | '\'' :: '\'' :: rest, lineNum, col, acc =>
      parseYamlSingleQuoted rest lineNum (col + 2) ('\'' :: acc)
  | '\'' :: rest, _, col, acc =>
      .ok (String.ofList acc.reverse, rest, col + 1)
  | c :: rest, lineNum, col, acc =>
      parseYamlSingleQuoted rest lineNum (col + 1) (c :: acc)

def parseYamlDoubleQuoted :
    List Char → Nat → Nat → List Char → Except YamlParseError (String × List Char × Nat)
  | [], lineNum, col, _ =>
      .error { pos := { line := lineNum, column := col }, reason := .unterminatedQuote }
  | '"' :: rest, _, col, acc =>
      .ok (String.ofList acc.reverse, rest, col + 1)
  | '\\' :: rest, lineNum, col, acc =>
      let escPos : YamlPos := { line := lineNum, column := col + 1 }
      match rest with
      | [] => .error { pos := escPos, reason := .unterminatedQuote }
      | '"' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('"' :: acc)
      | '\\' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('\\' :: acc)
      | '/' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('/' :: acc)
      | '0' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x00 :: acc)
      | 'a' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x07 :: acc)
      | 'b' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x08 :: acc)
      | 't' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('\t' :: acc)
      | 'n' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('\n' :: acc)
      | 'v' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x0B :: acc)
      | 'f' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x0C :: acc)
      | 'r' :: r => parseYamlDoubleQuoted r lineNum (col + 2) ('\r' :: acc)
      | 'e' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (Char.ofNat 0x1B :: acc)
      | ' ' :: r => parseYamlDoubleQuoted r lineNum (col + 2) (' ' :: acc)
      | 'x' :: h1 :: h2 :: r =>
          match yamlHex2 h1 h2 with
          | none => .error { pos := escPos, reason := .invalidEscape }
          | some v => parseYamlDoubleQuoted r lineNum (col + 4) (Char.ofNat v :: acc)
      | 'u' :: h1 :: h2 :: h3 :: h4 :: r =>
          match yamlHex4 h1 h2 h3 h4 with
          | none => .error { pos := escPos, reason := .invalidEscape }
          | some u1 =>
              if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
                match r with
                | '\\' :: 'u' :: l1 :: l2 :: l3 :: l4 :: r2 =>
                    match yamlHex4 l1 l2 l3 l4 with
                    | none =>
                        .error { pos := { line := lineNum, column := col + 7 }, reason := .invalidEscape }
                    | some u2 =>
                        if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
                          let cp := 0x10000 + (u1 - 0xD800) * 0x400 + (u2 - 0xDC00)
                          parseYamlDoubleQuoted r2 lineNum (col + 12) (Char.ofNat cp :: acc)
                        else
                          .error { pos := { line := lineNum, column := col + 6 }, reason := .invalidSurrogate u2 }
                | _ => .error { pos := { line := lineNum, column := col }, reason := .invalidSurrogate u1 }
              else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
                .error { pos := { line := lineNum, column := col }, reason := .invalidSurrogate u1 }
              else
                parseYamlDoubleQuoted r lineNum (col + 6) (Char.ofNat u1 :: acc)
      | 'U' :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: h8 :: r =>
          match yamlHex8 h1 h2 h3 h4 h5 h6 h7 h8 with
          | none => .error { pos := escPos, reason := .invalidEscape }
          | some cp =>
              if cp > 0x10FFFF || (0xD800 ≤ cp && cp ≤ 0xDFFF) then
                .error { pos := escPos, reason := .invalidSurrogate cp }
              else
                parseYamlDoubleQuoted r lineNum (col + 10) (Char.ofNat cp :: acc)
      | _ => .error { pos := escPos, reason := .invalidEscape }
  | c :: rest, lineNum, col, acc =>
      parseYamlDoubleQuoted rest lineNum (col + 1) (c :: acc)

def checkLeadingYamlIndicator (cs : List Char) (lineNum col : Nat) : Except YamlParseError Unit :=
  match cs with
  | '&' :: _ => .error { pos := { line := lineNum, column := col }, reason := .anchorNotAllowed }
  | '*' :: _ => .error { pos := { line := lineNum, column := col }, reason := .aliasNotAllowed }
  | '!' :: _ => .error { pos := { line := lineNum, column := col }, reason := .tagNotAllowed }
  | '%' :: _ => .error { pos := { line := lineNum, column := col }, reason := .directiveNotAllowed }
  | '?' :: [] => .error { pos := { line := lineNum, column := col }, reason := .explicitKeyNotAllowed }
  | '?' :: c :: _ =>
      if isYamlSpaceOrTab c then
        .error { pos := { line := lineNum, column := col }, reason := .explicitKeyNotAllowed }
      else
        .ok ()
  | c :: _ =>
      if isYamlFlowChar c then
        .error { pos := { line := lineNum, column := col }, reason := .flowSyntaxNotAllowed }
      else
        .ok ()
  | [] => .ok ()

def stripInlineYamlCommentLoop : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | '#' :: _, true, acc => acc.reverse
  | c :: rest, _, acc => stripInlineYamlCommentLoop rest (isYamlSpaceOrTab c) (c :: acc)

def stripInlineYamlComment (cs : List Char) : List Char :=
  stripInlineYamlCommentLoop cs true []

def scanUnquotedPlain (cs : List Char) (lineNum col : Nat) : Except YamlParseError Unit :=
  let rec go : List Char → Nat → Except YamlParseError Unit
    | [], _ => .ok ()
    | c :: rest, curCol =>
        if isYamlFlowChar c then
          .error { pos := { line := lineNum, column := curCol }, reason := .flowSyntaxNotAllowed }
        else if c == ':' then
          match rest with
          | [] => .error { pos := { line := lineNum, column := curCol }, reason := .unexpectedColon }
          | next :: _ =>
              if isYamlSpaceOrTab next then
                .error { pos := { line := lineNum, column := curCol }, reason := .unexpectedColon }
              else
                go rest (curCol + 1)
        else
          go rest (curCol + 1)
  go cs col

def parseYamlAsciiDigits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
      if '0' ≤ c && c ≤ '9' then
        parseYamlAsciiDigits rest (acc * 10 + (c.toNat - '0'.toNat))
      else
        none

def parseYamlPlainInt? (cs : List Char) : Option Int :=
  match cs with
  | ['0'] => some 0
  | ['-', '0'] => some 0
  | d :: rest =>
      if '1' ≤ d && d ≤ '9' then
        match parseYamlAsciiDigits rest (d.toNat - '0'.toNat) with
        | some n => some (Int.ofNat n)
        | none => none
      else if d == '-' then
        match rest with
        | d2 :: rest2 =>
            if '1' ≤ d2 && d2 ≤ '9' then
              match parseYamlAsciiDigits rest2 (d2.toNat - '0'.toNat) with
              | some n => some (-(Int.ofNat n))
              | none => none
            else
              none
        | [] => none
      else
        none
  | [] => none

def decodeYamlPlainScalar (cs : List Char) (lineNum col : Nat) : Except YamlParseError YamlValue :=
  match checkLeadingYamlIndicator cs lineNum col with
  | .error e => .error e
  | .ok () =>
      let uncommented := trimRightSpacesAndTabs (stripInlineYamlComment cs)
      if isYamlSeqMarker cs || isYamlSeqMarker uncommented then
        .error { pos := { line := lineNum, column := col }, reason := .unexpectedSequenceIndicator }
      else
        match scanUnquotedPlain uncommented lineNum col with
        | .error e => .error e
        | .ok () =>
            let text := String.ofList uncommented
            if text == "" || text == "null" || text == "~" then
              .ok .null
            else if text == "true" then
              .ok (.bool true)
            else if text == "false" then
              .ok (.bool false)
            else
              match parseYamlPlainInt? uncommented with
              | some n => .ok (.int n)
              | none => .ok (.str text)

def parseYamlInlineScalar (cs : List Char) (lineNum col : Nat) : Except YamlParseError YamlValue :=
  match cs with
  | [] => .ok .null
  | '#' :: _ => .ok .null
  | '"' :: rest =>
      match parseYamlDoubleQuoted rest lineNum (col + 1) [] with
      | .error e => .error e
      | .ok (s, after, afterCol) =>
          match checkYamlTrailingComment after lineNum afterCol with
          | .error e => .error e
          | .ok () => .ok (.str s)
  | '\'' :: rest =>
      match parseYamlSingleQuoted rest lineNum (col + 1) [] with
      | .error e => .error e
      | .ok (s, after, afterCol) =>
          match checkYamlTrailingComment after lineNum afterCol with
          | .error e => .error e
          | .ok () => .ok (.str s)
  | _ => decodeYamlPlainScalar cs lineNum col

inductive YamlMappingSplit where
  | notMapping
  | mapping (key : String) (valCol : Nat) (valChars : List Char)
  deriving @[expose] DecidableEq, @[expose] Repr

def findPlainMappingColon :
    List Char → Bool → Nat → List Char → Option (List Char × List Char × Nat)
  | [], _, _, _ => none
  | '#' :: _, true, _, _ => none
  | ':' :: rest, _, col, acc =>
      match rest with
      | [] => some (acc.reverse, [], col + 1)
      | next :: _ =>
          if isYamlSpaceOrTab next then
            some (acc.reverse, rest, col + 1)
          else
            findPlainMappingColon rest false (col + 1) (':' :: acc)
  | c :: rest, _, col, acc =>
      findPlainMappingColon rest (isYamlSpaceOrTab c) (col + 1) (c :: acc)

def scanKeyFlowChars : List Char → Nat → Except YamlParseError Unit
  | [], _ => .ok ()
  | c :: rest, col =>
      if isYamlFlowChar c then
        .error { pos := { line := 0, column := col }, reason := .flowSyntaxNotAllowed }
      else
        scanKeyFlowChars rest (col + 1)

def checkKeyFlowChars (cs : List Char) (lineNum col : Nat) : Except YamlParseError Unit :=
  match scanKeyFlowChars cs col with
  | .ok () => .ok ()
  | .error e => .error { pos := { line := lineNum, column := e.pos.column }, reason := e.reason }

def splitYamlMappingLine (cs : List Char) (lineNum col : Nat) :
    Except YamlParseError YamlMappingSplit :=
  match cs with
  | [] => .ok .notMapping
  | '"' :: rest =>
      match parseYamlDoubleQuoted rest lineNum (col + 1) [] with
      | .error e => .error e
      | .ok (key, after, afterCol) =>
          let (sp, afterSp) := skipSpacesAndTabsCount after 0
          match afterSp with
          | ':' :: [] => .ok (.mapping key (afterCol + sp + 1) [])
          | ':' :: next :: tail =>
              if isYamlSpaceOrTab next then
                .ok (.mapping key (afterCol + sp + 1) (next :: tail))
              else
                .ok .notMapping
          | _ => .ok .notMapping
  | '\'' :: rest =>
      match parseYamlSingleQuoted rest lineNum (col + 1) [] with
      | .error e => .error e
      | .ok (key, after, afterCol) =>
          let (sp, afterSp) := skipSpacesAndTabsCount after 0
          match afterSp with
          | ':' :: [] => .ok (.mapping key (afterCol + sp + 1) [])
          | ':' :: next :: tail =>
              if isYamlSpaceOrTab next then
                .ok (.mapping key (afterCol + sp + 1) (next :: tail))
              else
                .ok .notMapping
          | _ => .ok .notMapping
  | _ =>
      match checkLeadingYamlIndicator cs lineNum col with
      | .error e => .error e
      | .ok () =>
          if isYamlSeqMarker cs then
            .ok .notMapping
          else
            match findPlainMappingColon cs true col [] with
            | none => .ok .notMapping
            | some (rawKey, valChars, valCol) =>
                let keyChars := trimRightSpacesAndTabs rawKey
                match checkKeyFlowChars keyChars lineNum col with
                | .error e => .error e
                | .ok () =>
                    let key := String.ofList keyChars
                    if key == "" then
                      .error { pos := { line := lineNum, column := col }, reason := .emptyKey }
                    else if key == "<<" then
                      .error { pos := { line := lineNum, column := col }, reason := .mergeKeyNotAllowed }
                    else
                      .ok (.mapping key valCol valChars)

inductive YamlBlockStyle where
  | literal
  | folded
  deriving @[expose] DecidableEq, @[expose] Repr

inductive YamlBlockChomp where
  | clip
  | strip
  | keep
  deriving @[expose] DecidableEq, @[expose] Repr

structure YamlBlockHeader where
  style : YamlBlockStyle
  chomp : YamlBlockChomp
  indent : Option Nat
  deriving @[expose] DecidableEq, @[expose] Repr

def parseBlockHeaderMods :
    List Char → Nat → Nat → Option YamlBlockChomp → Option Nat →
    Except YamlParseError (YamlBlockChomp × Option Nat)
  | [], _, _, chompOpt, indOpt =>
      .ok (chompOpt.getD .clip, indOpt)
  | '-' :: rest, lineNum, col, none, indOpt =>
      parseBlockHeaderMods rest lineNum (col + 1) (some .strip) indOpt
  | '+' :: rest, lineNum, col, none, indOpt =>
      parseBlockHeaderMods rest lineNum (col + 1) (some .keep) indOpt
  | c :: rest, lineNum, col, chompOpt, indOpt =>
      if '1' ≤ c && c ≤ '9' then
        match indOpt with
        | none => parseBlockHeaderMods rest lineNum (col + 1) chompOpt (some (c.toNat - '0'.toNat))
        | some _ =>
            .error { pos := { line := lineNum, column := col }, reason := .invalidBlockScalarHeader }
      else if isYamlSpaceOrTab c then
        match checkYamlTrailingComment (c :: rest) lineNum col with
        | .error e => .error e
        | .ok () => .ok (chompOpt.getD .clip, indOpt)
      else
        .error { pos := { line := lineNum, column := col }, reason := .invalidBlockScalarHeader }

def parseYamlBlockHeader (cs : List Char) (lineNum col : Nat) :
    Except YamlParseError YamlBlockHeader :=
  match cs with
  | '|' :: rest =>
      match parseBlockHeaderMods rest lineNum (col + 1) none none with
      | .error e => .error e
      | .ok (chomp, indent) => .ok { style := .literal, chomp, indent }
  | '>' :: rest =>
      match parseBlockHeaderMods rest lineNum (col + 1) none none with
      | .error e => .error e
      | .ok (chomp, indent) => .ok { style := .folded, chomp, indent }
  | _ => .error { pos := { line := lineNum, column := col }, reason := .invalidBlockScalarHeader }

def findBlockAutoIndent :
    List YamlLine → Nat → Nat → Except YamlParseError (Option Nat)
  | [], _, _ => .ok none
  | ln :: rest, minIndent, maxBlank =>
      match measureYamlIndent ln.raw with
      | .blank sp => findBlockAutoIndent rest minIndent (max maxBlank sp)
      | .tab col =>
          let sp := col - 1
          if sp < minIndent then
            .ok none
          else if sp == 0 then
            .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
          else if sp < maxBlank then
            .error { pos := { line := ln.lineNum, column := col }, reason := .invalidIndentation }
          else
            .ok (some sp)
      | .content sp content =>
          if sp == 0 && (isYamlDocStart content || isYamlDocEnd content) then
            .ok none
          else if sp < minIndent then
            .ok none
          else if sp < maxBlank then
            .error { pos := { line := ln.lineNum, column := sp + 1 }, reason := .invalidIndentation }
          else
            .ok (some sp)

def collectBlockBlankOnly :
    List YamlLine → Nat → Nat → Nat × List YamlLine
  | [], _, count => (count, [])
  | ln :: rest, minIndent, count =>
      match measureYamlIndent ln.raw with
      | .blank _ => collectBlockBlankOnly rest minIndent (count + 1)
      | _ => (count, ln :: rest)

def collectBlockLines :
    List YamlLine → Nat → Nat → List (List Char) →
    Except YamlParseError (List (List Char) × List YamlLine)
  | [], _, _, acc => .ok (acc.reverse, [])
  | ln :: rest, contentIndent, minIndent, acc =>
      match measureYamlIndent ln.raw with
      | .blank sp =>
          let lineChars :=
            if sp > contentIndent then
              List.replicate (sp - contentIndent) ' '
            else
              []
          collectBlockLines rest contentIndent minIndent (lineChars :: acc)
      | .tab col =>
          let sp := col - 1
          if sp < contentIndent then
            if sp < minIndent then
              .ok (acc.reverse, ln :: rest)
            else
              .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
          else
            let stripped := ln.raw.drop contentIndent
            collectBlockLines rest contentIndent minIndent (stripped :: acc)
      | .content sp content =>
          if sp == 0 && (isYamlDocStart content || isYamlDocEnd content) then
            .ok (acc.reverse, ln :: rest)
          else if sp < contentIndent then
            .ok (acc.reverse, ln :: rest)
          else
            let stripped := ln.raw.drop contentIndent
            collectBlockLines rest contentIndent minIndent (stripped :: acc)

def splitTrailingEmptyLinesRev : List (List Char) → Nat → List (List Char) × Nat
  | [] :: rest, count => splitTrailingEmptyLinesRev rest (count + 1)
  | xs, count => (xs.reverse, count)

def isMoreIndentedLineChars : List Char → Bool
  | ' ' :: _ => true
  | '\t' :: _ => true
  | _ => false

inductive FoldPrevKind where
  | none
  | normal
  | moreIndented
  deriving @[expose] DecidableEq, @[expose] Repr

def joinBlockLinesChars : List (List Char) → List Char
  | [] => []
  | [line] => line
  | line :: rest => line ++ ('\n' :: joinBlockLinesChars rest)

def foldBlockLinesLoop :
    List (List Char) → FoldPrevKind → Nat → List (List Char) → List (List Char)
  | [], _, _, acc => acc.reverse
  | [] :: rest, prev, empties, acc =>
      foldBlockLinesLoop rest prev (empties + 1) acc
  | line :: rest, prev, empties, acc =>
      if isMoreIndentedLineChars line then
        let sep :=
          match prev with
          | .none => List.replicate empties '\n'
          | .normal | .moreIndented => '\n' :: List.replicate empties '\n'
        foldBlockLinesLoop rest .moreIndented 0 (line :: sep :: acc)
      else
        let sep :=
          match prev with
          | .none => List.replicate empties '\n'
          | .normal =>
              if empties == 0 then [' '] else List.replicate empties '\n'
          | .moreIndented => '\n' :: List.replicate empties '\n'
        foldBlockLinesLoop rest .normal 0 (line :: sep :: acc)

def foldBlockLinesChars (lines : List (List Char)) : List Char :=
  (foldBlockLinesLoop lines .none 0 []).flatten

def parseYamlBlockScalar (hdr : YamlBlockHeader) (parentIndent : Option Nat)
    (lines : List YamlLine) : Except YamlParseError (YamlValue × List YamlLine) :=
  let minIndent := match parentIndent with | none => 0 | some p => p + 1
  let indentOptRes : Except YamlParseError (Option Nat) :=
    match hdr.indent with
    | some d =>
        let ci := match parentIndent with | none => d | some p => p + d
        .ok (some ci)
    | none => findBlockAutoIndent lines minIndent 0
  match indentOptRes with
  | .error e => .error e
  | .ok none =>
      let (blankCount, restLines) := collectBlockBlankOnly lines minIndent 0
      let textChars :=
        match hdr.chomp with
        | .strip | .clip => []
        | .keep => List.replicate blankCount '\n'
      .ok (.str (String.ofList textChars), restLines)
  | .ok (some contentIndent) =>
      match collectBlockLines lines contentIndent minIndent [] with
      | .error e => .error e
      | .ok (rawLines, restLines) =>
          let (bodyLines, trailingEmptyCount) := splitTrailingEmptyLinesRev rawLines.reverse 0
          match bodyLines with
          | [] =>
              let textChars :=
                match hdr.chomp with
                | .strip | .clip => []
                | .keep => List.replicate trailingEmptyCount '\n'
              .ok (.str (String.ofList textChars), restLines)
          | _ =>
              let bodyChars :=
                match hdr.style with
                | .literal => joinBlockLinesChars bodyLines
                | .folded => foldBlockLinesChars bodyLines
              let suffixChars :=
                match hdr.chomp with
                | .strip => []
                | .clip => ['\n']
                | .keep => '\n' :: List.replicate trailingEmptyCount '\n'
              .ok (.str (String.ofList (bodyChars ++ suffixChars)), restLines)

def yamlEntriesHaveKey (entries : List (String × YamlValue)) (key : String) : Bool :=
  entries.any (fun p => p.1 == key)

def isBlockScalarStart (cs : List Char) : Bool :=
  match cs with
  | '|' :: _ => true
  | '>' :: _ => true
  | _ => false

mutual
  def parseYamlBlockNode (lines : List YamlLine) (remDepth : Nat) (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := 1, column := 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match skipYamlBlankAndComments lines with
        | .error e => .error e
        | .ok [] => .ok (.null, [])
        | .ok (ln :: rest) =>
            match measureYamlIndent ln.raw with
            | .blank _ => .ok (.null, rest)
            | .tab col =>
                .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
            | .content indent content =>
                if indent == 0 && (isYamlDocStart content || isYamlDocEnd content) then
                  .ok (.null, ln :: rest)
                else if isYamlSeqMarker content then
                  match remDepth with
                  | 0 =>
                      .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .maxDepthExceeded }
                  | d + 1 =>
                      parseYamlSequenceLoop (ln :: rest) indent d false [] fuel
                else if isBlockScalarStart content then
                  match parseYamlBlockHeader content ln.lineNum (indent + 1) with
                  | .error e => .error e
                  | .ok hdr => parseYamlBlockScalar hdr none rest
                else
                  match splitYamlMappingLine content ln.lineNum (indent + 1) with
                  | .error e => .error e
                  | .ok (.mapping key valCol valChars) =>
                      match remDepth with
                      | 0 =>
                          .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .maxDepthExceeded }
                      | d + 1 =>
                          match parseYamlMappingValue ln.lineNum indent valCol valChars rest d fuel with
                          | .error e => .error e
                          | .ok (firstVal, rest1) =>
                              parseYamlMappingLoop rest1 indent d [(key, firstVal)] fuel
                  | .ok .notMapping =>
                      match parseYamlInlineScalar content ln.lineNum (indent + 1) with
                      | .error e => .error e
                      | .ok val => .ok (val, rest)
  termination_by structural fuel

  def parseYamlMappingLoop (lines : List YamlLine) (mapIndent : Nat) (remDepth : Nat)
      (acc : List (String × YamlValue)) (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := 1, column := 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match skipYamlBlankAndComments lines with
        | .error e => .error e
        | .ok [] => .ok (.map acc.reverse, [])
        | .ok (ln :: rest) =>
            match measureYamlIndent ln.raw with
            | .blank _ => .ok (.map acc.reverse, rest)
            | .tab col =>
                .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
            | .content indent content =>
                if indent < mapIndent then
                  .ok (.map acc.reverse, ln :: rest)
                else if indent > mapIndent then
                  .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .invalidIndentation }
                else if indent == 0 && (isYamlDocStart content || isYamlDocEnd content) then
                  .ok (.map acc.reverse, ln :: rest)
                else
                  match splitYamlMappingLine content ln.lineNum (indent + 1) with
                  | .error e => .error e
                  | .ok .notMapping =>
                      .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .expectedMappingEntry }
                  | .ok (.mapping key valCol valChars) =>
                      if yamlEntriesHaveKey acc key then
                        .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .duplicateKey key }
                      else
                        match parseYamlMappingValue ln.lineNum mapIndent valCol valChars rest remDepth fuel with
                        | .error e => .error e
                        | .ok (val, rest1) =>
                            parseYamlMappingLoop rest1 mapIndent remDepth ((key, val) :: acc) fuel
  termination_by structural fuel

  def parseYamlMappingValue (keyLine keyIndent valCol : Nat) (valChars : List Char)
      (restLines : List YamlLine) (remDepth : Nat) (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := keyLine, column := valCol }, reason := .unexpectedEof }
    | fuel + 1 =>
        let (sp, afterSp) := skipSpacesAndTabsCount valChars 0
        let startCol := valCol + sp
        match afterSp with
        | [] =>
            parseYamlNestedAfterKey keyIndent restLines remDepth fuel
        | '#' :: _ =>
            parseYamlNestedAfterKey keyIndent restLines remDepth fuel
        | _ =>
            if isBlockScalarStart afterSp then
              match parseYamlBlockHeader afterSp keyLine startCol with
              | .error e => .error e
              | .ok hdr => parseYamlBlockScalar hdr (some keyIndent) restLines
            else
              match parseYamlInlineScalar afterSp keyLine startCol with
              | .error e => .error e
              | .ok val => .ok (val, restLines)
  termination_by structural fuel

  def parseYamlNestedAfterKey (keyIndent : Nat) (restLines : List YamlLine) (remDepth : Nat)
      (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := 1, column := 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match skipYamlBlankAndComments restLines with
        | .error e => .error e
        | .ok [] => .ok (.null, [])
        | .ok (ln :: tail) =>
            match measureYamlIndent ln.raw with
            | .blank _ => .ok (.null, tail)
            | .tab col =>
                .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
            | .content nextIndent nextContent =>
                if nextIndent == 0 && (isYamlDocStart nextContent || isYamlDocEnd nextContent) then
                  .ok (.null, ln :: tail)
                else if nextIndent > keyIndent then
                  parseYamlBlockNode (ln :: tail) remDepth fuel
                else if nextIndent == keyIndent && isYamlSeqMarker nextContent then
                  match remDepth with
                  | 0 =>
                      .error { pos := { line := ln.lineNum, column := nextIndent + 1 }, reason := .maxDepthExceeded }
                  | d + 1 =>
                      parseYamlSequenceLoop (ln :: tail) nextIndent d true [] fuel
                else
                  .ok (.null, ln :: tail)
  termination_by structural fuel

  def parseYamlSequenceLoop (lines : List YamlLine) (seqIndent : Nat) (remDepth : Nat)
      (allowSibling : Bool) (acc : List YamlValue) (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := 1, column := 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match skipYamlBlankAndComments lines with
        | .error e => .error e
        | .ok [] => .ok (.seq acc.reverse, [])
        | .ok (ln :: rest) =>
            match measureYamlIndent ln.raw with
            | .blank _ => .ok (.seq acc.reverse, rest)
            | .tab col =>
                .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
            | .content indent content =>
                if indent < seqIndent then
                  .ok (.seq acc.reverse, ln :: rest)
                else if indent > seqIndent then
                  .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .invalidIndentation }
                else if indent == 0 && (isYamlDocStart content || isYamlDocEnd content) then
                  .ok (.seq acc.reverse, ln :: rest)
                else if isYamlSeqMarker content then
                  let afterDash := content.drop 1
                  match parseYamlInlineItem ln.lineNum seqIndent afterDash rest remDepth fuel with
                  | .error e => .error e
                  | .ok (itemVal, rest1) =>
                      parseYamlSequenceLoop rest1 seqIndent remDepth allowSibling (itemVal :: acc) fuel
                else if allowSibling then
                  .ok (.seq acc.reverse, ln :: rest)
                else
                  .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .expectedSequenceItem }
  termination_by structural fuel

  def parseYamlInlineItem (lineNum seqIndent : Nat) (afterDash : List Char)
      (restLines : List YamlLine) (remDepth : Nat) (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := lineNum, column := seqIndent + 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match afterDash with
        | [] =>
            parseYamlNestedAfterDash seqIndent restLines remDepth fuel
        | '\t' :: _ =>
            .error { pos := { line := lineNum, column := seqIndent + 2 }, reason := .tabIndentation }
        | ' ' :: tailAfterSpace =>
            let (extraSp, itemChars) := skipSpacesCount tailAfterSpace 0
            let itemIndent := seqIndent + 2 + extraSp
            match itemChars with
            | [] => parseYamlNestedAfterDash seqIndent restLines remDepth fuel
            | '\t' :: _ =>
                .error { pos := { line := lineNum, column := itemIndent + 1 }, reason := .tabIndentation }
            | '#' :: _ => parseYamlNestedAfterDash seqIndent restLines remDepth fuel
            | _ =>
                if isYamlSeqMarker itemChars then
                  match remDepth with
                  | 0 =>
                      .error { pos := { line := lineNum, column := itemIndent + 1 }, reason := .maxDepthExceeded }
                  | d + 1 =>
                      match parseYamlInlineItem lineNum itemIndent (itemChars.drop 1) restLines d fuel with
                      | .error e => .error e
                      | .ok (firstItem, rest1) =>
                          parseYamlSequenceLoop rest1 itemIndent d false [firstItem] fuel
                else if isBlockScalarStart itemChars then
                  match parseYamlBlockHeader itemChars lineNum (itemIndent + 1) with
                  | .error e => .error e
                  | .ok hdr => parseYamlBlockScalar hdr (some seqIndent) restLines
                else
                  match splitYamlMappingLine itemChars lineNum (itemIndent + 1) with
                  | .error e => .error e
                  | .ok (.mapping key valCol valChars) =>
                      match remDepth with
                      | 0 =>
                          .error { pos := { line := lineNum, column := itemIndent + 1 }, reason := .maxDepthExceeded }
                      | d + 1 =>
                          match parseYamlMappingValue lineNum itemIndent valCol valChars restLines d fuel with
                          | .error e => .error e
                          | .ok (firstVal, rest1) =>
                              parseYamlMappingLoop rest1 itemIndent d [(key, firstVal)] fuel
                  | .ok .notMapping =>
                      match parseYamlInlineScalar itemChars lineNum (itemIndent + 1) with
                      | .error e => .error e
                      | .ok val => .ok (val, restLines)
        | _ =>
            .error { pos := { line := lineNum, column := seqIndent + 2 }, reason := .expectedSequenceItem }
  termination_by structural fuel

  def parseYamlNestedAfterDash (seqIndent : Nat) (restLines : List YamlLine) (remDepth : Nat)
      (fuel : Nat) :
      Except YamlParseError (YamlValue × List YamlLine) :=
    match fuel with
    | 0 => .error { pos := { line := 1, column := 1 }, reason := .unexpectedEof }
    | fuel + 1 =>
        match skipYamlBlankAndComments restLines with
        | .error e => .error e
        | .ok [] => .ok (.null, [])
        | .ok (ln :: tail) =>
            match measureYamlIndent ln.raw with
            | .blank _ => .ok (.null, tail)
            | .tab col =>
                .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
            | .content nextIndent nextContent =>
                if nextIndent == 0 && (isYamlDocStart nextContent || isYamlDocEnd nextContent) then
                  .ok (.null, ln :: tail)
                else if nextIndent > seqIndent then
                  parseYamlBlockNode (ln :: tail) remDepth fuel
                else
                  .ok (.null, ln :: tail)
  termination_by structural fuel
end

def verifyYamlDocEnd (lines : List YamlLine) : Except YamlParseError Unit :=
  match skipYamlBlankAndComments lines with
  | .error e => .error e
  | .ok [] => .ok ()
  | .ok (ln :: rest) =>
      match measureYamlIndent ln.raw with
      | .blank _ => .ok ()
      | .tab col => .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
      | .content indent content =>
          if indent == 0 && isYamlDocStart content then
            .error { pos := { line := ln.lineNum, column := 1 }, reason := .multiDocument }
          else if indent == 0 && isYamlDocEnd content then
            match checkYamlTrailingComment (content.drop 3) ln.lineNum 4 with
            | .error e => .error e
            | .ok () =>
                match skipYamlBlankAndComments rest with
                | .error e => .error e
                | .ok [] => .ok ()
                | .ok (nextLn :: _) =>
                    .error { pos := { line := nextLn.lineNum, column := 1 }, reason := .multiDocument }
          else
            .error { pos := { line := ln.lineNum, column := indent + 1 }, reason := .invalidIndentation }

def yamlFuel (lines : List YamlLine) : Nat :=
  lines.foldl (fun acc ln => acc + ln.raw.length + 4) 8

def parseYaml (input : String) (maxDepth : Nat := 64) : Except YamlParseError YamlValue :=
  let lines := splitYamlLines input
  let fuel := yamlFuel lines
  match skipYamlBlankAndComments lines with
  | .error e => .error e
  | .ok [] => .ok .null
  | .ok (ln :: rest) =>
      match measureYamlIndent ln.raw with
      | .blank _ => .ok .null
      | .tab col => .error { pos := { line := ln.lineNum, column := col }, reason := .tabIndentation }
      | .content indent content =>
          if indent == 0 && isYamlDocEnd content then
            match checkYamlTrailingComment (content.drop 3) ln.lineNum 4 with
            | .error e => .error e
            | .ok () =>
                match skipYamlBlankAndComments rest with
                | .error e => .error e
                | .ok [] => .ok .null
                | .ok (nextLn :: _) =>
                    .error { pos := { line := nextLn.lineNum, column := 1 }, reason := .multiDocument }
          else if indent == 0 && isYamlDocStart content then
            let afterMarker := content.drop 3
            let (sp, afterSp) := skipSpacesAndTabsCount afterMarker 0
            match afterSp with
            | [] =>
                match skipYamlBlankAndComments rest with
                | .error e => .error e
                | .ok [] => .ok .null
                | .ok (nextLn :: nextRest) =>
                    match measureYamlIndent nextLn.raw with
                    | .blank _ => .ok .null
                    | .tab col =>
                        .error { pos := { line := nextLn.lineNum, column := col }, reason := .tabIndentation }
                    | .content nextIndent nextContent =>
                        if nextIndent == 0 && isYamlDocStart nextContent then
                          .error { pos := { line := nextLn.lineNum, column := 1 }, reason := .multiDocument }
                        else if nextIndent == 0 && isYamlDocEnd nextContent then
                          match checkYamlTrailingComment (nextContent.drop 3) nextLn.lineNum 4 with
                          | .error e => .error e
                          | .ok () =>
                              match skipYamlBlankAndComments nextRest with
                              | .error e => .error e
                              | .ok [] => .ok .null
                              | .ok (afterEnd :: _) =>
                                  .error { pos := { line := afterEnd.lineNum, column := 1 }, reason := .multiDocument }
                        else
                          match parseYamlBlockNode (nextLn :: nextRest) maxDepth fuel with
                          | .error e => .error e
                          | .ok (val, trailing) =>
                              match verifyYamlDocEnd trailing with
                              | .error e => .error e
                              | .ok () => .ok val
            | '#' :: _ =>
                match skipYamlBlankAndComments rest with
                | .error e => .error e
                | .ok [] => .ok .null
                | .ok (nextLn :: nextRest) =>
                    match measureYamlIndent nextLn.raw with
                    | .blank _ => .ok .null
                    | .tab col =>
                        .error { pos := { line := nextLn.lineNum, column := col }, reason := .tabIndentation }
                    | .content nextIndent nextContent =>
                        if nextIndent == 0 && isYamlDocStart nextContent then
                          .error { pos := { line := nextLn.lineNum, column := 1 }, reason := .multiDocument }
                        else if nextIndent == 0 && isYamlDocEnd nextContent then
                          match checkYamlTrailingComment (nextContent.drop 3) nextLn.lineNum 4 with
                          | .error e => .error e
                          | .ok () =>
                              match skipYamlBlankAndComments nextRest with
                              | .error e => .error e
                              | .ok [] => .ok .null
                              | .ok (afterEnd :: _) =>
                                  .error { pos := { line := afterEnd.lineNum, column := 1 }, reason := .multiDocument }
                        else
                          match parseYamlBlockNode (nextLn :: nextRest) maxDepth fuel with
                          | .error e => .error e
                          | .ok (val, trailing) =>
                              match verifyYamlDocEnd trailing with
                              | .error e => .error e
                              | .ok () => .ok val
            | _ =>
                let valCol := 4 + sp
                if isBlockScalarStart afterSp then
                  match parseYamlBlockHeader afterSp ln.lineNum valCol with
                  | .error e => .error e
                  | .ok hdr =>
                      match parseYamlBlockScalar hdr none rest with
                      | .error e => .error e
                      | .ok (val, trailing) =>
                          match verifyYamlDocEnd trailing with
                          | .error e => .error e
                          | .ok () => .ok val
                else
                  match parseYamlInlineScalar afterSp ln.lineNum valCol with
                  | .error e => .error e
                  | .ok val =>
                      match verifyYamlDocEnd rest with
                      | .error e => .error e
                      | .ok () => .ok val
          else
            match parseYamlBlockNode (ln :: rest) maxDepth fuel with
            | .error e => .error e
            | .ok (val, trailing) =>
                match verifyYamlDocEnd trailing with
                | .error e => .error e
                | .ok () => .ok val

def YamlValue.isNull : YamlValue → Bool
  | .null => true
  | _ => false

def YamlValue.asString? : YamlValue → Option String
  | .str s => some s
  | _ => none

def YamlValue.asBool? : YamlValue → Option Bool
  | .bool b => some b
  | _ => none

def YamlValue.asInt? : YamlValue → Option Int
  | .int n => some n
  | _ => none

def YamlValue.asNat? : YamlValue → Option Nat
  | .int (Int.ofNat n) => some n
  | _ => none

def YamlValue.asSeq? : YamlValue → Option (List YamlValue)
  | .seq items => some items
  | _ => none

def YamlValue.asMap? : YamlValue → Option (List (String × YamlValue))
  | .map entries => some entries
  | _ => none

def YamlValue.getField? (v : YamlValue) (key : String) : Option YamlValue :=
  match v with
  | .map entries => (entries.find? (fun p => p.1 == key)).map Prod.snd
  | _ => none

def firstUnknownYamlKey? (entries : List (String × YamlValue)) (allowed : List String) :
    Option String :=
  (entries.find? (fun p => !allowed.contains p.1)).map Prod.fst

def rejectUnknownYamlKeys (entries : List (String × YamlValue)) (allowed : List String) :
    Except String Unit :=
  match firstUnknownYamlKey? entries allowed with
  | none => .ok ()
  | some k => .error ("unknown YAML key '" ++ k ++ "'")

def YamlValue.rejectUnknownKeys (v : YamlValue) (allowed : List String) :
    Except String (List (String × YamlValue)) :=
  match v with
  | .map entries =>
      match rejectUnknownYamlKeys entries allowed with
      | .ok () => .ok entries
      | .error msg => .error msg
  | _ => .error "expected YAML mapping"

end VandVCore
