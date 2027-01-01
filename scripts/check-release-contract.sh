#!/bin/sh
# Deterministic release contract verifier and deterministic archive packager for vandv.
# Runnable locally (make check-release-contract), in CI (.github/workflows/ci.yml),
# and in signed-tag releases (.github/workflows/release.yml).
set -eu

MAX_BINARY_BYTES=10485760
MAX_USTAR_EPOCH=8589934591
SCRIPT_NL='
'
SCRIPT_CR="$(printf '\r')"

usage() {
  cat >&2 <<EOF
usage:
  $0 [--binary <path>]
  $0 --self-test
  $0 --verify-version <tag> [--repo-dir <dir>] [--binary <path>]
  $0 --extract-notes <tag> [--changelog <path>] [--out <path>]
  $0 --verify-binary <binary> <target> <tag>
  $0 --package <binary> <target> <tag> <out-dir> [--repo-dir <dir>] [--source-date-epoch <epoch>]
  $0 --verify-checksums <dist-dir> <tag> [--write]
EOF
}

has_line_break() {
  case "$1" in
    *"$SCRIPT_NL"*|*"$SCRIPT_CR"*) return 0 ;;
    *) return 1 ;;
  esac
}

is_canonical_uint() {
  if [ -z "$1" ] || has_line_break "$1"; then return 1; fi
  case "$1" in
    0) return 0 ;;
    [123456789]*[!0123456789]*) return 1 ;;
    [123456789]*) return 0 ;;
    *) return 1 ;;
  esac
}

validate_semver_core() {
  vsc_ver="$1"
  if [ -z "$vsc_ver" ] || has_line_break "$vsc_ver"; then return 1; fi
  case "$vsc_ver" in
    *.*.*.*) return 1 ;;
    *.*.*) ;;
    *) return 1 ;;
  esac
  vsc_rest="${vsc_ver#*.}"
  is_canonical_uint "${vsc_ver%%.*}" || return 1
  is_canonical_uint "${vsc_rest%%.*}" || return 1
  is_canonical_uint "${vsc_rest#*.}" || return 1
}

validate_semver_tag() {
  vst_tag="$1"
  if [ -z "$vst_tag" ] || has_line_break "$vst_tag"; then
    echo "check-release-contract: invalid SemVer tag (empty or multiline)" >&2
    return 1
  fi
  case "$vst_tag" in
    v*) validate_semver_core "${vst_tag#v}" && return 0 ;;
  esac
  echo "check-release-contract: expected canonical SemVer tag v<MAJOR.MINOR.PATCH>, got '${vst_tag}'" >&2
  return 1
}

validate_target() {
  if [ -z "$1" ] || has_line_break "$1"; then
    echo "check-release-contract: invalid release target (empty or multiline)" >&2
    return 1
  fi
  case "$1" in
    darwin-arm64|linux-x86_64) return 0 ;;
    *)
      echo "check-release-contract: unsupported release target '${1}' (expected darwin-arm64 or linux-x86_64)" >&2
      return 1
      ;;
  esac
}

require_regular_file() {
  rrf_label="$1"
  rrf_path="$2"
  if [ -L "$rrf_path" ]; then
    echo "check-release-contract: refusing symlink ${rrf_label}: ${rrf_path}" >&2
    return 1
  fi
  if [ ! -e "$rrf_path" ] || [ ! -f "$rrf_path" ]; then
    echo "check-release-contract: missing or non-regular ${rrf_label}: ${rrf_path}" >&2
    return 1
  fi
  return 0
}

require_regular_dir() {
  rrd_label="$1"
  rrd_path="$2"
  if [ -L "$rrd_path" ]; then
    echo "check-release-contract: refusing symlink ${rrd_label}: ${rrd_path}" >&2
    return 1
  fi
  if [ ! -e "$rrd_path" ] || [ ! -d "$rrd_path" ]; then
    echo "check-release-contract: missing or non-directory ${rrd_label}: ${rrd_path}" >&2
    return 1
  fi
  return 0
}

resolve_regular_file() {
  rrf_label="$1"
  rrf_raw="$2"
  RESOLVED_FILE_PATH=""
  if [ -z "$rrf_raw" ] || has_line_break "$rrf_raw"; then
    echo "check-release-contract: invalid ${rrf_label} path (empty or multiline)" >&2
    return 1
  fi
  require_regular_file "$rrf_label" "$rrf_raw" || return 1
  rrf_dir="$(CDPATH='' cd -- "$(dirname -- "$rrf_raw")" && pwd)" || {
    echo "check-release-contract: failed to resolve directory for ${rrf_label}: ${rrf_raw}" >&2
    return 1
  }
  rrf_base="$(basename -- "$rrf_raw")" || return 1
  if [ "$rrf_dir" = "/" ]; then
    rrf_abs="/${rrf_base}"
  else
    rrf_abs="${rrf_dir}/${rrf_base}"
  fi
  if has_line_break "$rrf_abs"; then
    echo "check-release-contract: invalid resolved ${rrf_label} path" >&2
    return 1
  fi
  require_regular_file "$rrf_label" "$rrf_abs" || return 1
  RESOLVED_FILE_PATH="$rrf_abs"
  return 0
}

resolve_regular_dir() {
  rrd_label="$1"
  rrd_raw="$2"
  RESOLVED_DIR_PATH=""
  if [ -z "$rrd_raw" ] || has_line_break "$rrd_raw"; then
    echo "check-release-contract: invalid ${rrd_label} path (empty or multiline)" >&2
    return 1
  fi
  require_regular_dir "$rrd_label" "$rrd_raw" || return 1
  rrd_abs="$(CDPATH='' cd -- "$rrd_raw" && pwd)" || {
    echo "check-release-contract: failed to resolve ${rrd_label}: ${rrd_raw}" >&2
    return 1
  }
  if has_line_break "$rrd_abs"; then
    echo "check-release-contract: invalid resolved ${rrd_label} path" >&2
    return 1
  fi
  require_regular_dir "$rrd_label" "$rrd_abs" || return 1
  RESOLVED_DIR_PATH="$rrd_abs"
  return 0
}

resolve_regular_binary() {
  rrb_raw="$1"
  RESOLVED_BINARY_PATH=""
  resolve_regular_file "vandv binary" "$rrb_raw" || return 1
  rrb_abs="$RESOLVED_FILE_PATH"
  if [ ! -x "$rrb_raw" ] || [ ! -x "$rrb_abs" ]; then
    echo "check-release-contract: vandv binary is not executable: ${rrb_raw}" >&2
    return 1
  fi
  RESOLVED_BINARY_PATH="$rrb_abs"
  return 0
}

sha256_of_file() {
  resolve_regular_file "checksum input" "$1" || return 1
  sof_path="$RESOLVED_FILE_PATH"
  if [ "$(uname -s)" = "Linux" ]; then
    sof_out="$(sha256sum -- "$sof_path")" || return 1
  else
    sof_out="$(shasum -a 256 -- "$sof_path")" || return 1
  fi
  sof_hex="$(printf '%s\n' "$sof_out" | awk 'NR == 1 {print $1}')" || return 1
  if [ "${#sof_hex}" -ne 64 ] || has_line_break "$sof_hex"; then
    echo "check-release-contract: unexpected sha256 digest length for ${sof_path}" >&2
    return 1
  fi
  case "$sof_hex" in
    *[!0123456789abcdef]*)
      echo "check-release-contract: invalid sha256 digest for ${sof_path}" >&2
      return 1
      ;;
  esac
  printf '%s\n' "$sof_hex"
}

verify_sha256_manifest() {
  vsm_file="$1"
  require_regular_file "checksum manifest" "$vsm_file" || return 1
  if [ "$(uname -s)" = "Linux" ]; then
    sha256sum --check --strict -- "$vsm_file" || return 1
  else
    shasum -a 256 -c --strict -- "$vsm_file" || return 1
  fi
}

verify_checksum_manifest_format() {
  vcmf_file="$1"
  shift
  resolve_regular_file "checksum manifest" "$vcmf_file" || return 1
  vcmf_abs="$RESOLVED_FILE_PATH"
  ruby -e '
    path = ARGV.fetch(0)
    expected = ARGV.drop(1)
    abort("check-release-contract: internal error: empty expected manifest list") if expected.empty?
    raw = File.binread(path)
    if raw.empty? || !raw.end_with?("\n")
      abort("check-release-contract: checksum manifest #{path} must be non-empty and end with a single LF newline")
    end
    if raw.include?("\r") || raw.include?("\0")
      abort("check-release-contract: checksum manifest #{path} contains forbidden CR or NUL byte")
    end
    lines = raw.split("\n", -1)
    if lines.last != ""
      abort("check-release-contract: checksum manifest #{path} has unterminated trailing line")
    end
    lines.pop
    if lines.length != expected.length
      abort("check-release-contract: expected exactly #{expected.length} line(s) in #{path}, got #{lines.length}")
    end
    expected.each_with_index do |fname, idx|
      line = lines.fetch(idx)
      unless line.match?(/\A[0-9a-f]{64}  #{Regexp.escape(fname)}\z/)
        abort("check-release-contract: manifest entry #{idx + 1} in #{path} does not bind strictly to #{fname}: #{line.inspect}")
      end
    end
  ' -- "$vcmf_abs" "$@" || return 1
  return 0
}

list_tar_entries() {
  resolve_regular_file "archive" "$1" || return 1
  lte_archive="$RESOLVED_FILE_PATH"
  if [ "$(uname -s)" = "Darwin" ]; then
    pax -z -f "$lte_archive" || return 1
  else
    tar -tzf "$lte_archive" || return 1
  fi
}

format_touch_utc_stamp() {
  ftu_epoch="$1"
  if ! is_canonical_uint "$ftu_epoch"; then
    echo "check-release-contract: invalid SOURCE_DATE_EPOCH (expected canonical non-negative integer)" >&2
    return 1
  fi
  if [ "${#ftu_epoch}" -gt 10 ] || [ "$ftu_epoch" -gt "$MAX_USTAR_EPOCH" ]; then
    echo "check-release-contract: invalid SOURCE_DATE_EPOCH '${ftu_epoch}' (exceeds POSIX ustar maximum ${MAX_USTAR_EPOCH})" >&2
    return 1
  fi
  if [ "$(uname -s)" = "Darwin" ]; then
    ftu_stamp="$(date -u -r "$ftu_epoch" '+%Y%m%d%H%M.%S')" || return 1
  else
    ftu_stamp="$(date -u -d "@${ftu_epoch}" '+%Y%m%d%H%M.%S')" || return 1
  fi
  if [ "${#ftu_stamp}" -ne 15 ] || has_line_break "$ftu_stamp"; then
    echo "check-release-contract: invalid formatted UTC timestamp for SOURCE_DATE_EPOCH '${ftu_epoch}'" >&2
    return 1
  fi
  case "$ftu_stamp" in
    [0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789][0123456789].[0123456789][0123456789])
      ;;
    *)
      echo "check-release-contract: invalid formatted UTC timestamp for SOURCE_DATE_EPOCH '${ftu_epoch}'" >&2
      return 1
      ;;
  esac
  printf '%s\n' "$ftu_stamp"
}

extract_source_version() {
  resolve_regular_file "VandVCore/Version.lean" "$1" || return 1
  esv_file="$RESOLVED_FILE_PATH"
  awk '
    BEGIN { count = 0; ver = ""; bad = 0 }
    /^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*def[[:space:]]+toolVersion([[:space:]:]|$)/ {
      count++
      if ($0 ~ /^def toolVersion : String := "[^"]*"$/) {
        s = $0
        sub(/^def toolVersion : String := "/, "", s)
        sub(/"$/, "", s)
        ver = s
      } else {
        bad = 1
      }
    }
    END {
      if (bad || count != 1 || ver == "") {
        exit 1
      }
      print ver
    }
  ' < "$esv_file" || {
    echo "check-release-contract: expected single canonical toolVersion declaration in ${esv_file}" >&2
    return 1
  }
}

# Single authoritative CommonMark §4.5 (column-0 fenced code blocks) + §4.2 (ATX H1/H2)
# verifier for CHANGELOG baseline, version-section extraction, and release-notes hygiene.
# Outside column-0 fences, raw HTML / angle-bracket / comment-closer tokens are rejected
# unconditionally with zero inline backtick / link / GFM-table parser complexity.
run_markdown_contract() {
  ruby -e '
    def validate_utf8_and_controls!(raw, label)
      abort("check-release-contract: forbidden ASCII control character in #{label}") if raw.bytes.any? { |b| (b < 32 && b != 9 && b != 10) || b == 127 }
      utf8 = raw.dup.force_encoding(Encoding::UTF_8)
      abort("check-release-contract: #{label} is not valid UTF-8") unless utf8.valid_encoding?
      utf8
    end

    # Column-0 fences only: reject indented/container-embedded openers, indented closers, and unclosed fences fail-closed.
    INDENTED_FENCE_RE = /\A(?:[ \t]+|[ \t]*(?:>[ \t]*|(?:[-+*]|[0-9]{1,9}[.)])[ \t]+)+)(?:\x60{3,}[^\x60]*|~{3,}.*)\z/

    def parse_fenced_lines(utf8)
      records = []
      fence_char = nil
      fence_len = 0
      open_line = nil
      utf8.each_line.with_index(1) do |raw_line, lineno|
        line = raw_line.chomp("\n")
        if fence_char.nil?
          if (m = line.match(/\A(?:(\x60{3,})[^\x60]*|(~{3,}).*)\z/))
            ticks = m[1] || m[2]
            fence_char, fence_len, open_line = ticks[0], ticks.length, lineno
            records << [lineno, line, true]
          elsif line.match?(INDENTED_FENCE_RE)
            abort("check-release-contract: indented or container-embedded fenced code block not allowed at line #{lineno}")
          else
            records << [lineno, line, false]
          end
        else
          if line.match?(/\A#{Regexp.escape(fence_char)}{#{fence_len},}[ \t]*\z/)
            fence_char = open_line = nil
            fence_len = 0
          elsif line.match?(/\A {1,3}#{Regexp.escape(fence_char)}{#{fence_len},}[ \t]*\z/)
            abort("check-release-contract: indented closing code fence not allowed at line #{lineno}")
          end
          records << [lineno, line, true]
        end
      end
      abort("check-release-contract: unclosed fenced code block starting at line #{open_line}") unless fence_char.nil?
      records
    end

    def valid_iso_date?(d)
      return false unless d.match?(/\A[0-9]{4}-[0-9]{2}-[0-9]{2}\z/)
      y, m, day = d.split("-").map(&:to_i)
      return false if y < 1 || m < 1 || m > 12 || day < 1
      maxd = m == 2 ? (((y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)) ? 29 : 28) : ([4, 6, 9, 11].include?(m) ? 30 : 31)
      day <= maxd
    end

    def validate_notes_hygiene!(notes)
      abort("check-release-contract: release notes are empty") if notes.empty?
      utf8 = validate_utf8_and_controls!(notes, "release notes")
      home_re = Regexp.new("/(?:" + ["Users", "home", "root"].join("|") + ")/")
      abort("check-release-contract: forbidden machine-local home path in release notes") if utf8.match?(home_re)
      parse_fenced_lines(utf8).each do |lineno, line, is_fenced|
        next if is_fenced
        if line.match?(/<[A-Za-z\/!?]|--!?>/)
          abort("check-release-contract: forbidden raw HTML or angle-bracket token in release notes at line #{lineno}")
        end
      end
    end

    def parse_h2_bracket(line)
      return nil unless line.match?(/\A {0,3}##[ \t]+\[/)
      rest = line.sub(/\A {0,3}##[ \t]+/, "")
      close_idx = rest.index("]")
      return nil unless close_idx && close_idx > 1
      [rest[1...close_idx], rest[(close_idx + 1)..]]
    end

    mode = ARGV.fetch(0)
    case mode
    when "baseline"
      records = parse_fenced_lines(validate_utf8_and_controls!(File.binread(ARGV.fetch(1)), "CHANGELOG.md"))
      abort("check-release-contract: CHANGELOG.md must begin with \"# Changelog\"") if records.empty? || records.first[1] != "# Changelog"
      unreleased_count = 0
      seen = {}
      dups = []
      records.each do |_lineno, line, is_fenced|
        next if is_fenced
        parsed = parse_h2_bracket(line)
        next unless parsed
        tok, _suffix = parsed
        if tok == "Unreleased"
          abort("check-release-contract: malformed CHANGELOG.md heading: #{line}") unless line == "## [Unreleased]"
          unreleased_count += 1
          abort("check-release-contract: duplicate CHANGELOG.md section for [Unreleased]") if unreleased_count > 1
        else
          norm = tok.sub(/\Av/, "")
          dups << norm if seen[norm] && !dups.include?(norm)
          seen[norm] = true
          abort("check-release-contract: malformed CHANGELOG.md heading: #{line}") unless line.start_with?("## [")
        end
      end
      abort("check-release-contract: CHANGELOG.md must include \"## [Unreleased]\"") if unreleased_count == 0
      abort("check-release-contract: duplicate version section(s) in CHANGELOG.md: #{dups.join(", ")}") unless dups.empty?

    when "extract"
      tag, changelog_path, out_mode, out_path = ARGV.fetch(1), ARGV.fetch(2), ARGV.fetch(3), ARGV[4]
      records = parse_fenced_lines(validate_utf8_and_controls!(File.binread(changelog_path), "CHANGELOG.md"))
      target_ver = tag.sub(/\Av/, "")
      matches = 0
      capturing = false
      captured = []
      records.each do |_lineno, line, is_fenced|
        if !is_fenced && line.match?(/\A {0,3}\#{1,2}(?:[ \t]+|\z)/)
          capturing = false
          if (parsed = parse_h2_bracket(line)) && parsed[0].sub(/\Av/, "") == target_ver
            suffix = parsed[1]
            ok_suffix = line.start_with?("## [") && (suffix.empty? || (suffix.start_with?(" - ") && valid_iso_date?(suffix[3..])))
            abort("check-release-contract: malformed CHANGELOG.md heading for #{tag} (expected ## [vX.Y.Z] or ## [X.Y.Z] with optional \" - YYYY-MM-DD\")") unless ok_suffix
            matches += 1
            abort("check-release-contract: duplicate CHANGELOG.md section for #{tag}") if matches > 1
            capturing = true
            next
          end
        end
        next unless capturing
        if !is_fenced && line.match?(/\A {0,3}\[[^\]]+\]:(?:[ \t]*\z|[ \t]+<?https?:\/\/)/)
          capturing = false
          next
        end
        captured << line
      end
      abort("check-release-contract: missing CHANGELOG.md section for #{tag}") if matches == 0
      captured.shift while !captured.empty? && captured.first.match?(/\A[ \t]*\z/)
      captured.pop while !captured.empty? && captured.last.match?(/\A[ \t]*\z/)
      abort("check-release-contract: empty CHANGELOG.md section for #{tag}") if captured.empty?

      notes = captured.join("\n") + "\n"
      validate_notes_hygiene!(notes)
      case out_mode
      when "check-only"
      when "stdout"
        STDOUT.write(notes)
      when "file"
        abort("check-release-contract: missing notes output path") if out_path.nil? || out_path.empty?
        abort("check-release-contract: refusing symlink notes output path: #{out_path}") if File.symlink?(out_path)
        abort("check-release-contract: refusing non-regular notes output path: #{out_path}") if File.exist?(out_path) && !File.file?(out_path)
        begin
          File.open(out_path, File::WRONLY | File::CREAT | File::TRUNC | File::NOFOLLOW, 0o644) do |f|
            abort("check-release-contract: refusing non-regular notes output path: #{out_path}") unless f.stat.file?
            f.write(notes)
          end
        rescue Errno::ELOOP
          abort("check-release-contract: refusing symlink notes output path: #{out_path}")
        end
      else
        abort("check-release-contract: internal error: unsupported extract output mode #{out_mode}")
      end

    when "security"
      tag, sec_path = ARGV.fetch(1), ARGV.fetch(2)
      is_prerelease = (tag == "pre-release")
      inf = Float::INFINITY
      if is_prerelease
        t_maj = t_min = t_pat = nil
        t_lo = [0, 0, 0]
        t_hi = [0, inf, inf]
      else
        t_maj, t_min, t_pat = tag.sub(/\Av/, "").split(".").map(&:to_i)
        t_lo = [t_maj, t_min, t_pat]
        t_hi = t_lo
      end

      records = parse_fenced_lines(validate_utf8_and_controls!(File.binread(sec_path), "SECURITY.md"))
      matches = 0
      capturing = false
      section_lines = []
      prev_nonfenced = nil
      records.each do |lineno, line, is_fenced|
        if !is_fenced
          if prev_nonfenced && line.match?(/\A {0,3}(?:=+|-+)[ \t]*\z/) &&
             !prev_nonfenced[1].strip.empty? && !prev_nonfenced[1].include?("|")
            if prev_nonfenced[1].match?(/\A {0,3}Supported[ \t]+Versions[ \t]*\z/i)
              abort("check-release-contract: malformed SECURITY.md Setext heading at line #{prev_nonfenced[0]}: #{prev_nonfenced[1]}")
            end
            if capturing
              section_lines.pop if !section_lines.empty? && section_lines.last[0] == prev_nonfenced[0]
              capturing = false
            end
            prev_nonfenced = nil
            next
          end
          if line.match?(/\A {0,3}\#{1,6}(?:[ \t]+|\z)/)
            is_h1_or_h2 = line.match?(/\A {0,3}\#{1,2}(?:[ \t]+|\z)/)
            capturing = false if is_h1_or_h2
            if line.match?(/\A {0,3}\#{1,6}[ \t]+Supported[ \t]+Versions(?:[ \t]+#+)?[ \t]*\z/i)
              abort("check-release-contract: malformed SECURITY.md heading at line #{lineno}: #{line}") unless line == "## Supported Versions"
              matches += 1
              abort("check-release-contract: duplicate SECURITY.md section for Supported Versions") if matches > 1
              capturing = true
              prev_nonfenced = nil
              next
            end
            prev_nonfenced = nil
            next if is_h1_or_h2
          end
          section_lines << [lineno, line] if capturing
          prev_nonfenced = [lineno, line]
        else
          prev_nonfenced = nil
        end
      end
      abort("check-release-contract: missing SECURITY.md section \"## Supported Versions\"") if matches == 0
      abort("check-release-contract: empty SECURITY.md \"## Supported Versions\" section") if section_lines.all? { |_l, s| s.strip.empty? }

      split_table_cells = lambda do |s|
        cells = []
        cur = +""
        i = 0
        while i < s.length
          ch = s[i]
          if ch == "\\" && i + 1 < s.length && (s[i + 1] == "|" || s[i + 1] == "\\")
            cur << s[i, 2]
            i += 2
          elsif ch == "|"
            cells << cur
            cur = +""
            i += 1
          else
            cur << ch
            i += 1
          end
        end
        cells << cur
        cells.shift if s.start_with?("|")
        if s.end_with?("|")
          bs = 0
          k = s.length - 2
          while k >= 0 && s[k] == "\\"
            bs += 1
            k -= 1
          end
          cells.pop if bs.even?
        end
        cells
      end

      ver_re = /(?<![0-9.])(?:(?<![A-Za-z0-9])[vV])?([0-9]+)\.([0-9]+|[xX*])(?:\.([0-9]+|[xX*]))?((?:\.[A-Za-z0-9*]+)*)([A-Za-z0-9]*)(?:-([A-Za-z0-9.-]+))?(?:\+([A-Za-z0-9.-]+))?/

      intersects_target = lambda do |op, lo, hi|
        case op
        when :bare, :eq
          (lo <=> t_hi) <= 0 && (t_lo <=> hi) <= 0
        when :lt
          (t_lo <=> lo) < 0
        when :le
          (t_lo <=> hi) <= 0
        when :gt
          (hi <=> t_hi) < 0
        when :ge
          (lo <=> t_hi) <= 0
        when :ne
          !((lo <=> t_lo) <= 0 && (t_hi <=> hi) <= 0)
        else
          true
        end
      end

      validate_line = lambda do |lineno, text, is_no_row|
        pos = 0
        prev_lo = nil
        prev_end = nil
        while (m = ver_re.match(text, pos))
          tok = m[0]
          prefix = text[0...m.begin(0)]
          between = prev_end ? text[prev_end...m.begin(0)] : nil
          maj_s, min_s, pat_s, extra_s, trail_s, pre_s, build_s = m[1], m[2], m[3], m[4], m[5], m[6], m[7]
          pos = m.end(0)

          if !extra_s.empty? || !trail_s.empty?
            abort("check-release-contract: malformed version token #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
          end
          if maj_s.match?(/\A0[0-9]/) || min_s.match?(/\A0[0-9]/) || (pat_s && pat_s.match?(/\A0[0-9]/))
            abort("check-release-contract: non-canonical version token #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
          end
          if pre_s || build_s
            abort("check-release-contract: prerelease or build-metadata version token #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
          end

          min_wild = min_s.match?(/\A[xX*]\z/)
          pat_wild = pat_s && pat_s.match?(/\A[xX*]\z/)
          if min_wild && !pat_s.nil?
            abort("check-release-contract: malformed version token #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
          end

          maj = maj_s.to_i
          lo, hi =
            if min_wild
              [[maj, 0, 0], [maj, inf, inf]]
            elsif pat_s.nil? || pat_wild
              min_v = min_s.to_i
              [[maj, min_v, 0], [maj, min_v, inf]]
            else
              min_v = min_s.to_i
              pat_v = pat_s.to_i
              [[maj, min_v, pat_v], [maj, min_v, pat_v]]
            end

          is_spanned_range = prev_lo && between &&
            between.match?(/\A[ \t\x60*_]*(?:-|–|—|to|\.\.)[ \t\x60*_]*\z/i)

          op_prefix = prefix.sub(/[ \t\x60*_]+\z/, "")
          op_prefix = op_prefix.sub(/(?:(?<![A-Za-z0-9])[A-Za-z][A-Za-z0-9_]*-)+\z/, "").sub(/[ \t\x60*_]+\z/, "")
          op =
            if op_prefix.end_with?("<=", "≤", "&lt;=")
              :le
            elsif op_prefix.end_with?(">=", "≥", "&gt;=")
              :ge
            elsif op_prefix.end_with?("!=", "≠")
              :ne
            elsif op_prefix.end_with?("==", "=")
              :eq
            elsif op_prefix.end_with?("<", "&lt;")
              :lt
            elsif op_prefix.end_with?(">", "&gt;")
              :gt
            elsif op_prefix.end_with?("~", "^")
              :unsupported_range
            else
              :bare
            end

          if op == :unsupported_range
            abort("check-release-contract: unsupported range operator before #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
          end

          if is_no_row
            if is_spanned_range
              if (prev_lo <=> hi) > 0
                abort("check-release-contract: malformed reversed version range ending at #{tok.inspect} in SECURITY.md Supported Versions at line #{lineno}")
              end
              if (prev_lo <=> t_hi) <= 0 && (t_lo <=> hi) <= 0
                target_label = is_prerelease ? "pre-release 0.x series" : "current release #{tag}"
                abort("check-release-contract: SECURITY.md Supported Versions marks #{target_label} unsupported via range ending at #{tok.inspect} at line #{lineno}")
              end
            end
            if intersects_target.call(op, lo, hi)
              target_label = is_prerelease ? "pre-release 0.x series" : "current release #{tag}"
              abort("check-release-contract: SECURITY.md Supported Versions marks #{target_label} unsupported via #{tok.inspect} at line #{lineno}")
            end
          elsif is_prerelease
            if !min_wild
              abort("check-release-contract: SECURITY.md Supported Versions pins concrete version #{tok.inspect} during pre-release 0.0.0-dev at line #{lineno}")
            elsif maj != 0 || ![:bare, :eq, :ge].include?(op)
              abort("check-release-contract: SECURITY.md Supported Versions entry #{tok.inspect} does not match pre-release 0.0.0-dev at line #{lineno}")
            end
          else
            if op == :bare || op == :eq
              unless intersects_target.call(op, lo, hi)
                abort("check-release-contract: SECURITY.md Supported Versions entry #{tok.inspect} does not match #{tag} at line #{lineno}")
              end
            elsif op == :ge
              unless intersects_target.call(op, lo, hi) && lo[0] == t_maj && (min_wild || lo[1] == t_min)
                abort("check-release-contract: SECURITY.md Supported Versions entry #{tok.inspect} does not match #{tag} at line #{lineno}")
              end
            else
              abort("check-release-contract: SECURITY.md Supported Versions entry #{tok.inspect} uses disallowed operator #{op} for #{tag} at line #{lineno}")
            end
          end

          prev_lo = lo
          prev_end = pos
        end
      end

      saw_header = false
      supported_rows = 0
      section_lines.each do |lineno, line|
        stripped = line.strip
        next if stripped.empty?
        if line.match?(/<[A-Za-z\/!?]|--!?>|&#(?:[0-9]+|x[0-9A-Fa-f]+);|\\[0-9.vVxX*<>=-]/)
          abort("check-release-contract: forbidden raw HTML, numeric entity, or escaped version syntax in SECURITY.md Supported Versions at line #{lineno}")
        end
        if stripped.include?("|")
          next if stripped.match?(/\A\|?(?:[ \t]*:?-+:?[ \t]*\|)+[ \t]*:?-+:?[ \t]*\|?\z/)
          raw_cells = split_table_cells.call(stripped)
          if raw_cells.length >= 2
            c0 = raw_cells[0].strip.gsub(/[*_\x60]/, "").strip.downcase
            c1 = raw_cells[1].strip.gsub(/[*_\x60]/, "").strip.downcase
            if c0 == "version" && c1 == "supported"
              saw_header = true
              raw_cells.drop(2).each { |extra_cell| validate_line.call(lineno, extra_cell, false) }
              next
            end
            unless saw_header
              abort("check-release-contract: malformed SECURITY.md Supported Versions table row before header at line #{lineno}")
            end
            if c1 == "yes"
              supported_rows += 1
              validate_line.call(lineno, raw_cells[0], false)
              raw_cells.drop(2).each { |extra_cell| validate_line.call(lineno, extra_cell, false) }
            elsif c1 == "no"
              if raw_cells[0].match?(/\bmain\b/i)
                abort("check-release-contract: SECURITY.md Supported Versions marks main unsupported at line #{lineno}")
              end
              validate_line.call(lineno, raw_cells[0], true)
              raw_cells.drop(2).each { |extra_cell| validate_line.call(lineno, extra_cell, false) }
            else
              abort("check-release-contract: unrecognized SECURITY.md Supported table value #{raw_cells[1].strip.inspect} at line #{lineno} (expected Yes or No)")
            end
            next
          end
        end
        validate_line.call(lineno, line, false)
      end

      if supported_rows == 0
        abort("check-release-contract: SECURITY.md \"## Supported Versions\" must include at least one supported (Yes) row")
      end
    else
      abort("check-release-contract: internal error: unsupported markdown mode #{mode}")
    end
  ' -- "$@" || return 1
  return 0
}

check_changelog_baseline() {
  resolve_regular_file "CHANGELOG.md" "$1" || return 1
  run_markdown_contract baseline "$RESOLVED_FILE_PATH" || return 1
  return 0
}

extract_changelog_notes() {
  ecn_tag="$1"
  ecn_raw_changelog="$2"
  ecn_out_mode="$3"
  ecn_out="$4"

  validate_semver_tag "$ecn_tag" || return 1
  resolve_regular_file "CHANGELOG.md" "$ecn_raw_changelog" || return 1
  ecn_changelog="$RESOLVED_FILE_PATH"
  if [ "$ecn_out_mode" = "file" ]; then
    if [ -z "$ecn_out" ] || has_line_break "$ecn_out"; then
      echo "check-release-contract: invalid notes output path (empty or multiline)" >&2
      return 1
    fi
    run_markdown_contract extract "$ecn_tag" "$ecn_changelog" file "$ecn_out" || return 1
  else
    run_markdown_contract extract "$ecn_tag" "$ecn_changelog" "$ecn_out_mode" || return 1
  fi
  return 0
}

check_readme_badge_parity() {
  crbp_tag="$1"
  validate_semver_tag "$crbp_tag" || return 1
  resolve_regular_file "README.md" "$2" || return 1
  crbp_readme="$RESOLVED_FILE_PATH"
  ruby -e '
    tag = ARGV.fetch(0)
    raw = File.binread(ARGV.fetch(1))
    text = raw.force_encoding(Encoding::UTF_8)
    abort("check-release-contract: README.md is not valid UTF-8") unless text.valid_encoding?
    valid_re = /\A#{Regexp.escape(tag)}-[A-Za-z0-9_]+(?:\?[^\s)"'\''<>]*)?\z/
    text.scan(%r{https://img\.shields\.io/badge/release-([^\s)"'\''<>]*)}) do |m|
      token = m.fetch(0)
      unless token.match?(valid_re)
        abort("check-release-contract: README.md static release badge does not match #{tag}: release-#{token}")
      end
    end
  ' -- "$crbp_tag" "$crbp_readme" || return 1
}

check_security_supported_versions() {
  cssv_tag="$1"
  if [ "$cssv_tag" != "pre-release" ]; then
    validate_semver_tag "$cssv_tag" || return 1
  fi
  resolve_regular_file "SECURITY.md" "$2" || return 1
  run_markdown_contract security "$cssv_tag" "$RESOLVED_FILE_PATH" || return 1
  return 0
}

verify_binary_version_and_caps() {
  resolve_regular_binary "$1" || return 1
  vbvc_bin="$RESOLVED_BINARY_PATH"
  vbvc_expected_ver="$2"

  vbvc_ver_out="$("$vbvc_bin" --version)" || return 1
  vbvc_expected_line="vandv ${vbvc_expected_ver}"
  if [ "$vbvc_ver_out" != "$vbvc_expected_line" ]; then
    echo "check-release-contract: binary --version '${vbvc_ver_out}' does not match expected '${vbvc_expected_line}'" >&2
    return 1
  fi

  vbvc_caps_out="$("$vbvc_bin" capabilities --json)" || return 1
  if [ -z "$vbvc_caps_out" ]; then
    echo "check-release-contract: binary capabilities --json produced empty output" >&2
    return 1
  fi
  if ! printf '%s\n' "$vbvc_caps_out" | jq -s -e --arg ver "$vbvc_expected_ver" \
    'length == 1 and (.[0] | type == "object" and .tool == "vandv" and .version == $ver and (.commands | type == "array" and length > 0))' >/dev/null 2>&1; then
    echo "check-release-contract: binary capabilities --json failed contract check for version '${vbvc_expected_ver}'" >&2
    return 1
  fi
  return 0
}

verify_version_parity() {
  vvp_tag="$1"
  vvp_raw_repo_dir="$2"
  vvp_has_binary="$3"
  vvp_binary="$4"

  validate_semver_tag "$vvp_tag" || return 1
  resolve_regular_dir "repository directory" "$vvp_raw_repo_dir" || return 1
  vvp_repo_dir="$RESOLVED_DIR_PATH"
  vvp_expected_ver="${vvp_tag#v}"

  vvp_source_ver="$(extract_source_version "${vvp_repo_dir}/VandVCore/Version.lean")" || return 1
  if [ "$vvp_source_ver" != "$vvp_expected_ver" ]; then
    echo "check-release-contract: VandVCore/Version.lean toolVersion '${vvp_source_ver}' does not match tag '${vvp_expected_ver}'" >&2
    return 1
  fi

  extract_changelog_notes "$vvp_tag" "${vvp_repo_dir}/CHANGELOG.md" check-only "" || return 1

  check_readme_badge_parity "$vvp_tag" "${vvp_repo_dir}/README.md" || return 1
  check_security_supported_versions "$vvp_tag" "${vvp_repo_dir}/SECURITY.md" || return 1

  if [ "$vvp_has_binary" -eq 1 ]; then
    verify_binary_version_and_caps "$vvp_binary" "$vvp_expected_ver" || return 1
  fi
  return 0
}

verify_binary_links() {
  resolve_regular_binary "$1" || return 1
  vbl_bin="$RESOLVED_BINARY_PATH"
  vbl_target="$2"

  vbl_os="$(uname -s)"
  vbl_arch="$(uname -m)"
  if [ "$vbl_target" = "darwin-arm64" ]; then
    if [ "$vbl_os" != "Darwin" ] || [ "$vbl_arch" != "arm64" ]; then
      echo "check-release-contract: host ${vbl_os}/${vbl_arch} does not match target ${vbl_target}" >&2
      return 1
    fi
    vbl_out="$(otool -L "$vbl_bin")" || return 1
    vbl_deps="$(printf '%s\n' "$vbl_out" | tail -n +2 | sed 's/^[[:space:]]*//; s/ (compatibility version [^)]*)$//; /^$/d')" || return 1
    if [ -z "$vbl_deps" ]; then
      echo "check-release-contract: otool -L reported zero dynamic libraries for ${vbl_bin}" >&2
      return 1
    fi
    vbl_bad=0
    while IFS= read -r vbl_lib; do
      [ -n "$vbl_lib" ] || continue
      case "$vbl_lib" in
        /usr/lib/libSystem.B.dylib|/usr/lib/libc++.dylib|/usr/lib/libc++.1.dylib|/usr/lib/libobjc.A.dylib|/usr/lib/libz.1.dylib|/usr/lib/libiconv.2.dylib)
          ;;
        *)
          echo "check-release-contract: disallowed macOS dynamic library dependency: ${vbl_lib}" >&2
          vbl_bad=1
          ;;
      esac
    done <<EOF
$vbl_deps
EOF
    [ "$vbl_bad" -eq 0 ] || return 1
  elif [ "$vbl_target" = "linux-x86_64" ]; then
    if [ "$vbl_os" != "Linux" ] || [ "$vbl_arch" != "x86_64" ]; then
      echo "check-release-contract: host ${vbl_os}/${vbl_arch} does not match target ${vbl_target}" >&2
      return 1
    fi
    vbl_out="$(ldd "$vbl_bin")" || return 1
    if [ -z "$vbl_out" ]; then
      echo "check-release-contract: ldd produced empty output for ${vbl_bin}" >&2
      return 1
    fi
    if printf '%s\n' "$vbl_out" | grep -qi 'not found'; then
      echo "check-release-contract: unresolved dynamic library reported by ldd for ${vbl_bin}" >&2
      return 1
    fi
    vbl_count=0
    vbl_bad=0
    while IFS= read -r vbl_line; do
      vbl_trimmed="$(printf '%s' "$vbl_line" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//')"
      [ -n "$vbl_trimmed" ] || continue
      vbl_count=$((vbl_count + 1))
      case "$vbl_trimmed" in
        *" => "*)
          vbl_rhs="${vbl_trimmed#* => }"
          vbl_resolved="${vbl_rhs% (0x*)}"
          case "$vbl_resolved" in
            /lib/*|/lib64/*|/usr/lib/*)
              case "$vbl_resolved" in
                */../*|*/..|*[[:space:]]*)
                  echo "check-release-contract: disallowed Linux dynamic library path: ${vbl_resolved}" >&2
                  vbl_bad=1
                  continue
                  ;;
              esac
              ;;
            *)
              echo "check-release-contract: disallowed Linux dynamic library path: ${vbl_resolved}" >&2
              vbl_bad=1
              continue
              ;;
          esac
          vbl_base="$(basename -- "$vbl_resolved")"
          ;;
        *)
          vbl_tok="${vbl_trimmed% (0x*)}"
          case "$vbl_tok" in
            linux-vdso.so.1|/lib64/ld-linux-x86-64.so.2|/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2)
              vbl_base="$(basename -- "$vbl_tok")"
              ;;
            *)
              echo "check-release-contract: disallowed Linux dynamic library entry: ${vbl_trimmed}" >&2
              vbl_bad=1
              continue
              ;;
          esac
          ;;
      esac
      case "$vbl_base" in
        linux-vdso.so.1|ld-linux-x86-64.so.2|libc.so.6|libm.so.6|libpthread.so.0|libdl.so.2|librt.so.1|libgcc_s.so.1|libstdc++.so.6|libc++.so.1|libc++abi.so.1|libatomic.so.1|libunwind.so.1|libunwind.so.8)
          ;;
        *)
          echo "check-release-contract: disallowed Linux dynamic library dependency: ${vbl_base}" >&2
          vbl_bad=1
          ;;
      esac
    done <<EOF
$vbl_out
EOF
    if [ "$vbl_count" -eq 0 ]; then
      echo "check-release-contract: ldd reported zero dependency entries for ${vbl_bin}" >&2
      return 1
    fi
    [ "$vbl_bad" -eq 0 ] || return 1
  else
    validate_target "$vbl_target" || return 1
    return 1
  fi
  return 0
}

verify_binary_symbols() {
  resolve_regular_binary "$1" || return 1
  vbs_bin="$RESOLVED_BINARY_PATH"
  vbs_raw="$(nm -g "$vbs_bin")" || {
    echo "check-release-contract: nm -g failed for ${vbs_bin}" >&2
    return 1
  }
  vbs_syms="$(printf '%s\n' "$vbs_raw" | awk 'NF > 0 {print $NF}')" || return 1
  if [ -z "$vbs_syms" ]; then
    echo "check-release-contract: nm -g produced empty symbol output for ${vbs_bin}" >&2
    return 1
  fi
  if ! printf '%s\n' "$vbs_syms" | grep -Eq '^_?(runtime_|meta_)?initialize_Init(_|$)'; then
    echo "check-release-contract: missing Init module initializer symbol in ${vbs_bin}" >&2
    return 1
  fi
  if ! printf '%s\n' "$vbs_syms" | grep -Eq '^_?(runtime_|meta_)?initialize_vandv_VandVCore(_|$)'; then
    echo "check-release-contract: missing VandVCore module initializer symbol in ${vbs_bin}" >&2
    return 1
  fi
  if ! printf '%s\n' "$vbs_syms" | grep -Eq '^_?(runtime_|meta_)?initialize_vandv_VandVShell(_|$)'; then
    echo "check-release-contract: missing VandVShell module initializer symbol in ${vbs_bin}" >&2
    return 1
  fi
  if ! printf '%s\n' "$vbs_syms" | grep -Eq '^_?(runtime_|meta_)?initialize_vandv_VandVCLI(_|$)'; then
    echo "check-release-contract: missing VandVCLI module initializer symbol in ${vbs_bin}" >&2
    return 1
  fi
  vbs_bad_inits="$(printf '%s\n' "$vbs_syms" \
    | grep -E '^_?(runtime_|meta_)?initialize_' \
    | grep -Ev '^_?(runtime_|meta_)?initialize_((Init|Std)(_|$)|vandv_(VandVCore|VandVShell|VandVCLI)(_|$)|vandv__ffi_VandVFFI(_|$))' \
    || true)"
  if [ -n "$vbs_bad_inits" ]; then
    echo "check-release-contract: forbidden non-Init/Std module initializer symbol(s) in ${vbs_bin}:" >&2
    printf '%s\n' "$vbs_bad_inits" | head -n 10 >&2
    return 1
  fi
  vbs_bad_extra="$(printf '%s\n' "$vbs_syms" | grep -E '(^_?l_Lake_|_VandVAudit_)' || true)"
  if [ -n "$vbs_bad_extra" ]; then
    echo "check-release-contract: forbidden Lake/VandVAudit symbol(s) in ${vbs_bin}:" >&2
    printf '%s\n' "$vbs_bad_extra" | head -n 10 >&2
    return 1
  fi
  return 0
}

verify_binary_contract() {
  vbc_raw_bin="$1"
  vbc_target="$2"
  vbc_expected_ver="$3"

  validate_target "$vbc_target" || return 1
  resolve_regular_binary "$vbc_raw_bin" || return 1
  vbc_bin="$RESOLVED_BINARY_PATH"

  vbc_size="$(wc -c < "$vbc_bin" | tr -d '[:space:]')" || return 1
  if [ "$vbc_size" -le 0 ] || [ "$vbc_size" -gt "$MAX_BINARY_BYTES" ]; then
    echo "check-release-contract: binary size ${vbc_size} bytes outside allowed range (1..${MAX_BINARY_BYTES})" >&2
    return 1
  fi

  verify_binary_version_and_caps "$vbc_bin" "$vbc_expected_ver" || return 1
  verify_binary_links "$vbc_bin" "$vbc_target" || return 1
  verify_binary_symbols "$vbc_bin" || return 1
  return 0
}

verify_release_binary() {
  vrb_bin="$1"
  vrb_target="$2"
  vrb_tag="$3"

  validate_semver_tag "$vrb_tag" || return 1
  verify_binary_contract "$vrb_bin" "$vrb_target" "${vrb_tag#v}" || return 1
  return 0
}

verify_archive_contents() {
  resolve_regular_file "release archive" "$1" || return 1
  vac_archive="$RESOLVED_FILE_PATH"

  ruby -rzlib -e '
    archive = ARGV.fetch(0)
    max_bin = Integer(ARGV.fetch(1))
    max_uncompressed = max_bin + 4_194_304

    raw_hdr = File.binread(archive, 10)
    if raw_hdr.nil? || raw_hdr.bytesize < 10 || raw_hdr.getbyte(0) != 0x1f || raw_hdr.getbyte(1) != 0x8b || raw_hdr.getbyte(2) != 0x08
      abort("check-release-contract: invalid gzip header in #{archive}")
    end
    gz_flags = raw_hdr.getbyte(3)
    gz_mtime = raw_hdr.byteslice(4, 4).unpack1("V")
    if gz_flags != 0 || gz_mtime != 0
      abort("check-release-contract: non-deterministic gzip header (flags=0x#{gz_flags.to_s(16)}, mtime=#{gz_mtime}) in #{archive}")
    end

    expected = [
      { name: "LICENSE", mode: 0o644, min_size: 1, max_size: 1_048_576 },
      { name: "README.md", mode: 0o644, min_size: 1, max_size: 1_048_576 },
      { name: "vandv", mode: 0o755, min_size: 1, max_size: max_bin }
    ]

    entries = []
    File.open(archive, "rb") do |io|
      gz = Zlib::GzipReader.new(io)
      seen_eof = false
      total_read = 0
      while (blk = gz.read(512))
        total_read += blk.bytesize
        if total_read > max_uncompressed
          abort("check-release-contract: decompressed tar stream exceeds safe bound (#{max_uncompressed} bytes) in #{archive}")
        end
        if blk.bytesize != 512
          abort("check-release-contract: truncated tar block (#{blk.bytesize} bytes) in #{archive}")
        end
        if blk.bytes.all?(&:zero?)
          seen_eof = true
          next
        end
        if seen_eof
          abort("check-release-contract: unexpected non-zero tar block after EOF in #{archive}")
        end

        chk_str = blk.byteslice(148, 8).sub(/\0.*\z/m, "").strip
        unless chk_str.match?(/\A[0-7]+\z/)
          abort("check-release-contract: invalid tar header checksum field in #{archive}")
        end
        expected_chk = chk_str.to_i(8)
        calc_chk = blk.bytes.each_with_index.sum { |b, idx| (idx >= 148 && idx < 156) ? 32 : b }
        unless calc_chk == expected_chk
          abort("check-release-contract: tar header checksum mismatch in #{archive}")
        end

        name = blk.byteslice(0, 100).sub(/\0.*\z/m, "")
        mode_s = blk.byteslice(100, 8).sub(/\0.*\z/m, "").strip
        uid_s = blk.byteslice(108, 8).sub(/\0.*\z/m, "").strip
        gid_s = blk.byteslice(116, 8).sub(/\0.*\z/m, "").strip
        size_s = blk.byteslice(124, 12).sub(/\0.*\z/m, "").strip
        mtime_s = blk.byteslice(136, 12).sub(/\0.*\z/m, "").strip
        typeflag = blk.byteslice(156, 1)
        linkname = blk.byteslice(157, 100).sub(/\0.*\z/m, "")
        magic = blk.byteslice(257, 6)
        uname = blk.byteslice(265, 32).sub(/\0.*\z/m, "")
        gname = blk.byteslice(297, 32).sub(/\0.*\z/m, "")
        prefix = blk.byteslice(345, 155).sub(/\0.*\z/m, "")

        if typeflag == "x" || typeflag == "g" || typeflag == "L" || typeflag == "K"
          abort("check-release-contract: forbidden PAX/GNU extended header (typeflag=#{typeflag.inspect}) in #{archive}")
        end
        unless typeflag == "0" || typeflag == "\0"
          abort("check-release-contract: refusing non-regular tar entry #{name.inspect} (typeflag=#{typeflag.inspect}) in #{archive}")
        end
        unless linkname.empty?
          abort("check-release-contract: refusing tar entry #{name.inspect} with linkname #{linkname.inspect} in #{archive}")
        end
        unless magic == "ustar\0"
          abort("check-release-contract: expected POSIX ustar archive header, got magic=#{magic.inspect} in #{archive}")
        end
        unless prefix.empty?
          abort("check-release-contract: unexpected ustar prefix #{prefix.inspect} for #{name.inspect} in #{archive}")
        end
        if name.match?(%r{(?:\A|/)\._})
          abort("check-release-contract: forbidden AppleDouble metadata entry #{name.inspect} in #{archive}")
        end
        unless [mode_s, uid_s, gid_s, size_s, mtime_s].all? { |s| s.match?(/\A[0-7]+\z/) }
          abort("check-release-contract: non-octal tar metadata for #{name.inspect} in #{archive}")
        end

        mode = mode_s.to_i(8) & 0o7777
        uid = uid_s.to_i(8)
        gid = gid_s.to_i(8)
        size = size_s.to_i(8)

        unless uid == 0 && gid == 0 && uname.empty? && gname.empty?
          abort("check-release-contract: non-normalized tar owner for #{name.inspect} (uid=#{uid}, gid=#{gid}, uname=#{uname.inspect}, gname=#{gname.inspect}) in #{archive}")
        end

        entries << { name: name, mode: mode, size: size }

        padded = ((size + 511) / 512) * 512
        rem = padded
        while rem > 0
          chunk = gz.read(rem > 65536 ? 65536 : rem)
          if chunk.nil? || chunk.empty?
            abort("check-release-contract: truncated file payload for #{name.inspect} in #{archive}")
          end
          total_read += chunk.bytesize
          if total_read > max_uncompressed
            abort("check-release-contract: decompressed tar stream exceeds safe bound (#{max_uncompressed} bytes) in #{archive}")
          end
          rem -= chunk.bytesize
        end
      end
      abort("check-release-contract: missing tar EOF blocks in #{archive}") unless seen_eof
      unused = gz.unused
      gz.finish
      trailing_io = io.read(1)
      unless (unused.nil? || unused.empty?) && trailing_io.nil? && io.eof?
        abort("check-release-contract: trailing bytes or concatenated gzip member after archive stream in #{archive}")
      end
    end

    unless entries.length == expected.length
      abort("check-release-contract: expected #{expected.length} regular tar entries in #{archive}, got #{entries.length}")
    end

    expected.each_with_index do |exp, idx|
      got = entries.fetch(idx)
      unless got[:name] == exp[:name]
        abort("check-release-contract: tar entry #{idx} name #{got[:name].inspect} != #{exp[:name].inspect} in #{archive}")
      end
      unless got[:mode] == exp[:mode]
        abort("check-release-contract: tar entry #{got[:name]} mode #{format("%04o", got[:mode])} != #{format("%04o", exp[:mode])} in #{archive}")
      end
      if got[:size] < exp[:min_size] || got[:size] > exp[:max_size]
        abort("check-release-contract: tar entry #{got[:name]} size #{got[:size]} outside allowed range (#{exp[:min_size]}..#{exp[:max_size]}) in #{archive}")
      end
    end
  ' -- "$vac_archive" "$MAX_BINARY_BYTES" || return 1

  vac_entries="$(list_tar_entries "$vac_archive")" || return 1
  vac_expected="$(printf 'LICENSE\nREADME.md\nvandv')"
  if [ "$vac_entries" != "$vac_expected" ]; then
    echo "check-release-contract: unexpected archive entries in ${vac_archive}; expected LICENSE, README.md, vandv; got:" >&2
    printf '%s\n' "$vac_entries" >&2
    return 1
  fi
  return 0
}

package_release_archive() {
  pra_raw_bin="$1"
  pra_target="$2"
  pra_tag="$3"
  pra_raw_out_dir="$4"
  pra_raw_repo_dir="$5"
  pra_has_epoch="$6"
  pra_epoch="$7"

  validate_target "$pra_target" || return 1
  validate_semver_tag "$pra_tag" || return 1
  resolve_regular_binary "$pra_raw_bin" || return 1
  pra_bin="$RESOLVED_BINARY_PATH"
  pra_size="$(wc -c < "$pra_bin" | tr -d '[:space:]')" || return 1
  if [ "$pra_size" -le 0 ] || [ "$pra_size" -gt "$MAX_BINARY_BYTES" ]; then
    echo "check-release-contract: binary size ${pra_size} bytes outside allowed range (1..${MAX_BINARY_BYTES})" >&2
    return 1
  fi

  resolve_regular_dir "repository directory" "$pra_raw_repo_dir" || return 1
  pra_repo_dir="$RESOLVED_DIR_PATH"
  require_regular_file "LICENSE" "${pra_repo_dir}/LICENSE" || return 1
  require_regular_file "README.md" "${pra_repo_dir}/README.md" || return 1

  if [ "$pra_has_epoch" -eq 0 ]; then
    pra_epoch="$(git -C "$pra_repo_dir" log -1 --format=%ct HEAD)" || return 1
  fi
  pra_stamp="$(format_touch_utc_stamp "$pra_epoch")" || return 1

  if [ -z "$pra_raw_out_dir" ] || has_line_break "$pra_raw_out_dir"; then
    echo "check-release-contract: invalid output directory (empty or multiline)" >&2
    return 1
  fi
  if [ -L "$pra_raw_out_dir" ]; then
    echo "check-release-contract: refusing symlink output directory: ${pra_raw_out_dir}" >&2
    return 1
  fi
  mkdir -p -- "$pra_raw_out_dir" || return 1
  resolve_regular_dir "output directory" "$pra_raw_out_dir" || return 1
  pra_out_dir="$RESOLVED_DIR_PATH"

  pra_stage_raw="$(mktemp -d)" || return 1
  if ! resolve_regular_dir "staging directory" "$pra_stage_raw"; then
    rm -rf -- "$pra_stage_raw"
    return 1
  fi
  pra_stage="$RESOLVED_DIR_PATH"
  pra_cleanup() {
    rm -rf -- "$pra_stage"
  }
  trap pra_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  cp -- "${pra_repo_dir}/LICENSE" "${pra_stage}/LICENSE" || return 1
  cp -- "${pra_repo_dir}/README.md" "${pra_stage}/README.md" || return 1
  cp -- "$pra_bin" "${pra_stage}/vandv" || return 1
  chmod -- 0644 "${pra_stage}/LICENSE" "${pra_stage}/README.md" || return 1
  chmod -- 0755 "${pra_stage}/vandv" || return 1
  TZ=UTC touch -t "$pra_stamp" -- "${pra_stage}/LICENSE" "${pra_stage}/README.md" "${pra_stage}/vandv" || return 1

  pra_archive_name="vandv-${pra_tag}-${pra_target}.tar.gz"
  pra_archive_path="${pra_out_dir}/${pra_archive_name}"
  if [ -L "$pra_archive_path" ] || { [ -e "$pra_archive_path" ] && [ ! -f "$pra_archive_path" ]; }; then
    echo "check-release-contract: refusing symlink or non-regular archive output: ${pra_archive_path}" >&2
    return 1
  fi

  pra_tmp_tar="${pra_stage}/${pra_archive_name}.tar"
  pra_tmp_archive="${pra_stage}/${pra_archive_name}"
  if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
    LC_ALL=C COPYFILE_DISABLE=1 tar \
      --format=ustar \
      --sort=name \
      --numeric-owner \
      --owner=0 \
      --group=0 \
      --mtime="@${pra_epoch}" \
      -C "$pra_stage" \
      -cf "$pra_tmp_tar" \
      LICENSE README.md vandv || return 1
  else
    LC_ALL=C COPYFILE_DISABLE=1 tar \
      --format ustar \
      --no-xattrs \
      --no-fflags \
      --no-acls \
      --numeric-owner \
      --uid 0 \
      --gid 0 \
      --uname "" \
      --gname "" \
      -C "$pra_stage" \
      -cf "$pra_tmp_tar" \
      LICENSE README.md vandv || return 1
  fi
  gzip -n -9 < "$pra_tmp_tar" > "$pra_tmp_archive" || return 1
  rm -f -- "$pra_tmp_tar" || return 1

  verify_archive_contents "$pra_tmp_archive" || return 1
  mv -f -- "$pra_tmp_archive" "$pra_archive_path" || return 1

  pra_sha="$(sha256_of_file "$pra_archive_path")" || return 1
  if [ -L "${pra_archive_path}.sha256" ] || { [ -e "${pra_archive_path}.sha256" ] && [ ! -f "${pra_archive_path}.sha256" ]; }; then
    echo "check-release-contract: refusing symlink or non-regular checksum output: ${pra_archive_path}.sha256" >&2
    return 1
  fi
  printf '%s  %s\n' "$pra_sha" "$pra_archive_name" > "${pra_archive_path}.sha256" || return 1
  verify_checksum_manifest_format "${pra_archive_path}.sha256" "$pra_archive_name" || return 1
  (
    cd -- "$pra_out_dir" &&
    verify_sha256_manifest "${pra_archive_name}.sha256" >/dev/null
  ) || return 1

  rm -rf -- "$pra_stage" || return 1
  trap - EXIT INT TERM
  return 0
}

verify_release_checksums() {
  vrc_raw_dist_dir="$1"
  vrc_tag="$2"
  vrc_write="$3"

  validate_semver_tag "$vrc_tag" || return 1
  resolve_regular_dir "dist directory" "$vrc_raw_dist_dir" || return 1
  vrc_dist_dir="$RESOLVED_DIR_PATH"

  vrc_darwin="vandv-${vrc_tag}-darwin-arm64.tar.gz"
  vrc_linux="vandv-${vrc_tag}-linux-x86_64.tar.gz"

  require_regular_file "darwin archive" "${vrc_dist_dir}/${vrc_darwin}" || return 1
  require_regular_file "linux archive" "${vrc_dist_dir}/${vrc_linux}" || return 1
  verify_archive_contents "${vrc_dist_dir}/${vrc_darwin}" || return 1
  verify_archive_contents "${vrc_dist_dir}/${vrc_linux}" || return 1

  if [ "$vrc_write" -eq 1 ]; then
    for vrc_arch in "$vrc_darwin" "$vrc_linux"; do
      vrc_sidecar="${vrc_dist_dir}/${vrc_arch}.sha256"
      require_regular_file "per-target sha256" "$vrc_sidecar" || return 1
      verify_checksum_manifest_format "$vrc_sidecar" "$vrc_arch" || return 1
      (
        cd -- "$vrc_dist_dir" &&
        verify_sha256_manifest "${vrc_arch}.sha256" >/dev/null
      ) || return 1
      rm -f -- "$vrc_sidecar" || return 1
    done

    if [ -L "${vrc_dist_dir}/SHA256SUMS.txt" ] || { [ -e "${vrc_dist_dir}/SHA256SUMS.txt" ] && [ ! -f "${vrc_dist_dir}/SHA256SUMS.txt" ]; }; then
      echo "check-release-contract: refusing symlink or non-regular SHA256SUMS.txt" >&2
      return 1
    fi
    vrc_darwin_sha="$(sha256_of_file "${vrc_dist_dir}/${vrc_darwin}")" || return 1
    vrc_linux_sha="$(sha256_of_file "${vrc_dist_dir}/${vrc_linux}")" || return 1
    {
      printf '%s  %s\n' "$vrc_darwin_sha" "$vrc_darwin"
      printf '%s  %s\n' "$vrc_linux_sha" "$vrc_linux"
    } > "${vrc_dist_dir}/SHA256SUMS.txt" || return 1
  fi

  require_regular_file "SHA256SUMS.txt" "${vrc_dist_dir}/SHA256SUMS.txt" || return 1

  vrc_dir_entries="$(
    for vrc_item in "$vrc_dist_dir"/* "$vrc_dist_dir"/.[!.]* "$vrc_dist_dir"/..?*; do
      if [ -e "$vrc_item" ] || [ -L "$vrc_item" ]; then
        basename -- "$vrc_item"
      fi
    done | LC_ALL=C sort
  )" || return 1
  vrc_expected_dir="$(printf '%s\n%s\n%s' "SHA256SUMS.txt" "$vrc_darwin" "$vrc_linux" | LC_ALL=C sort)" || return 1
  if [ "$vrc_dir_entries" != "$vrc_expected_dir" ]; then
    echo "check-release-contract: unexpected files in release directory ${vrc_dist_dir}:" >&2
    printf '%s\n' "$vrc_dir_entries" >&2
    return 1
  fi

  verify_checksum_manifest_format "${vrc_dist_dir}/SHA256SUMS.txt" "$vrc_darwin" "$vrc_linux" || return 1

  (
    cd -- "$vrc_dist_dir" &&
    verify_sha256_manifest SHA256SUMS.txt
  ) || return 1
  return 0
}

check_release_workflow() {
  resolve_regular_file "release workflow" "$1" || return 1
  crw_path="$RESOLVED_FILE_PATH"

  ruby -ryaml -e '
    path = ARGV.fetch(0)
    raw = File.read(path)
    doc = YAML.respond_to?(:safe_load_file) ? YAML.safe_load_file(path) : YAML.safe_load(raw)
    abort("check-release-contract: release workflow must be a YAML mapping") unless doc.is_a?(Hash)

    on_cfg = doc.key?("on") ? doc["on"] : doc[true]
    unless on_cfg.is_a?(Hash) && on_cfg.keys == ["push"] &&
           on_cfg["push"].is_a?(Hash) && on_cfg["push"].keys == ["tags"] &&
           on_cfg["push"]["tags"] == ["v*"]
      abort("check-release-contract: release.yml must trigger strictly on push.tags: [\"v*\"]")
    end

    unless doc.key?("permissions") && doc["permissions"].is_a?(Hash) && doc["permissions"].empty?
      abort("check-release-contract: release.yml must declare top-level permissions: {}")
    end

    conc = doc["concurrency"]
    unless conc.is_a?(Hash) && conc["cancel-in-progress"] == false
      abort("check-release-contract: release.yml must set concurrency.cancel-in-progress: false")
    end

    jobs = doc["jobs"]
    abort("check-release-contract: release.yml must define jobs") unless jobs.is_a?(Hash) && !jobs.empty?
    unless jobs.size == 3
      abort("check-release-contract: release.yml must define strictly 3 closed jobs (ci, build, publish), got #{jobs.size}: #{jobs.keys.join(", ")}")
    end

    sha_pin_re = /\A[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+(?:\/[A-Za-z0-9_.-]+)?@[0-9a-f]{40}\z/
    local_use_re = /\A\.\/\.github\/(?:workflows|actions)\/[A-Za-z0-9_.-]+(?:\.yml)?\z/

    ci_job = nil
    build_job = nil
    publish_job = nil
    attest_seen = false
    download_pattern_seen = false
    release_create_seen = false
    run_blocks = []

    jobs.each do |job_id, job|
      abort("check-release-contract: job #{job_id} must be a mapping") unless job.is_a?(Hash)
      perms = job["permissions"]
      abort("check-release-contract: job #{job_id} must declare explicit permissions") unless perms.is_a?(Hash)

      if job.key?("uses")
        uses_val = job["uses"]
        unless uses_val.is_a?(String) && (uses_val.match?(sha_pin_re) || uses_val.match?(local_use_re))
          abort("check-release-contract: job #{job_id} has unpinned uses: #{uses_val.inspect}")
        end
        unless uses_val == "./.github/workflows/ci.yml"
          abort("check-release-contract: unexpected reusable workflow job #{job_id}: #{uses_val.inspect}")
        end
        unless perms == { "contents" => "read" }
          abort("check-release-contract: CI workflow_call job must have permissions: { contents: read }")
        end
        abort("check-release-contract: duplicate CI workflow_call job") if ci_job
        ci_job = job_id
        next
      end

      abort("check-release-contract: job #{job_id} must set timeout-minutes") unless job["timeout-minutes"].is_a?(Integer)

      steps = job["steps"]
      abort("check-release-contract: job #{job_id} must declare steps") unless steps.is_a?(Array) && !steps.empty?
      steps.each_with_index do |step, idx|
        abort("check-release-contract: job #{job_id} step #{idx} must be a mapping") unless step.is_a?(Hash)
        if step.key?("uses")
          uses_val = step["uses"]
          unless uses_val.is_a?(String) && (uses_val.match?(sha_pin_re) || uses_val.match?(local_use_re))
            abort("check-release-contract: job #{job_id} step #{idx} has unpinned uses: #{uses_val.inspect}")
          end
          if uses_val.start_with?("actions/checkout@")
            with_cfg = step["with"]
            unless with_cfg.is_a?(Hash) && with_cfg["persist-credentials"] == false
              abort("check-release-contract: job #{job_id} step #{idx} actions/checkout must set persist-credentials: false")
            end
          end
          if uses_val.start_with?("actions/download-artifact@")
            with_cfg = step["with"]
            if with_cfg.is_a?(Hash) && with_cfg["pattern"] == "dist-*" && with_cfg["merge-multiple"] == true
              download_pattern_seen = true
            else
              abort("check-release-contract: actions/download-artifact must set pattern: dist-* and merge-multiple: true")
            end
          end
          if uses_val.start_with?("actions/attest-build-provenance@")
            attest_seen = true
            unless perms == { "contents" => "write", "id-token" => "write", "attestations" => "write" }
              abort("check-release-contract: attest-build-provenance job has unexpected permissions: #{perms.inspect}")
            end
          end
        end
        if step.key?("run")
          run_str = step["run"].to_s
          expr_open = "$" + "{{"
          if run_str.include?(expr_open)
            abort("check-release-contract: job #{job_id} step #{idx} interpolates expression inside run: block")
          end
          run_blocks << run_str
          if run_str.include?("gh release create")
            unless run_str.include?("--verify-tag")
              abort("check-release-contract: gh release create must pass --verify-tag")
            end
            release_create_seen = true
          end
        end
      end

      strat = job["strategy"]
      is_build = false
      if strat.is_a?(Hash) && strat["matrix"].is_a?(Hash) && strat["matrix"]["include"].is_a?(Array)
        inc = strat["matrix"]["include"]
        targets = inc.map { |entry| entry["target"] }.compact.sort
        oses = inc.map { |entry| entry["os"] }.compact.sort
        if targets == ["darwin-arm64", "linux-x86_64"] && oses == ["macos-latest", "ubuntu-24.04"]
          unless perms == { "contents" => "read" }
            abort("check-release-contract: build job must scope permissions to { contents: read }")
          end
          abort("check-release-contract: duplicate build job") if build_job
          build_job = job_id
          is_build = true
        end
      end

      if !is_build
        unless perms == { "contents" => "write", "id-token" => "write", "attestations" => "write" }
          abort("check-release-contract: unexpected job #{job_id} with permissions #{perms.inspect} (outside closed ci/build/publish allowlist)")
        end
        unless job["runs-on"] == "ubuntu-24.04"
          abort("check-release-contract: publish job must run on ubuntu-24.04")
        end
        abort("check-release-contract: duplicate publish job") if publish_job
        publish_job = job_id
      end
    end

    abort("check-release-contract: release.yml missing workflow_call job invoking ./.github/workflows/ci.yml") unless ci_job
    abort("check-release-contract: release.yml missing darwin-arm64 + linux-x86_64 build job") unless build_job
    abort("check-release-contract: release.yml missing publish job") unless publish_job
    abort("check-release-contract: release.yml missing actions/download-artifact pattern: dist-*") unless download_pattern_seen
    abort("check-release-contract: release.yml missing SHA-pinned actions/attest-build-provenance step") unless attest_seen
    abort("check-release-contract: release.yml missing gh release create --verify-tag step") unless release_create_seen

    build_needs = Array(jobs[build_job]["needs"])
    abort("check-release-contract: build job must depend on CI job #{ci_job}") unless build_needs.include?(ci_job)
    pub_needs = Array(jobs[publish_job]["needs"])
    unless pub_needs.include?(ci_job) && pub_needs.include?(build_job)
      abort("check-release-contract: publish job must depend on both #{ci_job} and #{build_job}")
    end

    all_runs = run_blocks.join("\n")
    [
      "check-release-contract.sh",
      "--verify-version",
      "--verify-binary",
      "--package",
      "--verify-checksums",
      "--extract-notes",
      "merge-base --is-ancestor",
      "git cat-file -t",
      ".verification.verified"
    ].each do |needle|
      unless all_runs.include?(needle)
        abort("check-release-contract: release.yml run steps missing required check: #{needle}")
      end
    end
  ' -- "$crw_path" || return 1
}

detect_host_target() {
  dht_os="$(uname -s)"
  dht_arch="$(uname -m)"
  if [ "$dht_os" = "Darwin" ] && [ "$dht_arch" = "arm64" ]; then
    printf '%s\n' "darwin-arm64"
  elif [ "$dht_os" = "Linux" ] && [ "$dht_arch" = "x86_64" ]; then
    printf '%s\n' "linux-x86_64"
  else
    echo "check-release-contract: unsupported host platform ${dht_os}/${dht_arch}" >&2
    return 1
  fi
}

run_live_repo_check() {
  rlrc_has_binary="${1:-0}"
  rlrc_binary="${2:-}"
  rlrc_bin_abs=""
  if [ "$rlrc_has_binary" -eq 1 ]; then
    resolve_regular_binary "$rlrc_binary" || return 1
    rlrc_bin_abs="$RESOLVED_BINARY_PATH"
  fi

  repo_root="$(git rev-parse --show-toplevel)" || return 1
  cd -- "$repo_root" || return 1

  for req_tool in ruby jq awk grep sed tar gzip nm; do
    if ! command -v "$req_tool" >/dev/null 2>&1; then
      echo "check-release-contract: ${req_tool} is required on PATH" >&2
      return 1
    fi
  done

  require_regular_file "LICENSE" "LICENSE" || return 1
  require_regular_file "README.md" "README.md" || return 1
  require_regular_file "SECURITY.md" "SECURITY.md" || return 1
  check_changelog_baseline "CHANGELOG.md" || return 1
  check_release_workflow ".github/workflows/release.yml" || return 1

  src_ver="$(extract_source_version "VandVCore/Version.lean")" || return 1
  if [ "$src_ver" = "0.0.0-dev" ]; then
    check_security_supported_versions "pre-release" "${repo_root}/SECURITY.md" || return 1
    rlrc_mode="pre-release"
    rlrc_dry_tag="v0.0.0"
  else
    if ! validate_semver_core "$src_ver"; then
      echo "check-release-contract: VandVCore/Version.lean toolVersion '${src_ver}' must be 0.0.0-dev or canonical SemVer" >&2
      return 1
    fi
    verify_version_parity "v${src_ver}" "$repo_root" 0 "" || return 1
    rlrc_mode="release"
    rlrc_dry_tag="v${src_ver}"
  fi

  if [ "$rlrc_has_binary" -eq 1 ]; then
    rlrc_target="$(detect_host_target)" || return 1
    verify_binary_contract "$rlrc_bin_abs" "$rlrc_target" "$src_ver" || return 1
    rlrc_epoch="$(git log -1 --format=%ct HEAD)" || return 1
    rlrc_tmp_raw="$(mktemp -d)" || return 1
    if ! resolve_regular_dir "temporary directory" "$rlrc_tmp_raw"; then
      rm -rf -- "$rlrc_tmp_raw"
      return 1
    fi
    rlrc_tmp="$RESOLVED_DIR_PATH"
    rlrc_cleanup() {
      rm -rf -- "$rlrc_tmp"
    }
    trap rlrc_cleanup EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    ( package_release_archive "$rlrc_bin_abs" "$rlrc_target" "$rlrc_dry_tag" "${rlrc_tmp}/d1" "$repo_root" 1 "$rlrc_epoch" ) || return 1
    ( package_release_archive "$rlrc_bin_abs" "$rlrc_target" "$rlrc_dry_tag" "${rlrc_tmp}/d2" "$repo_root" 1 "$rlrc_epoch" ) || return 1
    rlrc_sha1="$(sha256_of_file "${rlrc_tmp}/d1/vandv-${rlrc_dry_tag}-${rlrc_target}.tar.gz")" || return 1
    rlrc_sha2="$(sha256_of_file "${rlrc_tmp}/d2/vandv-${rlrc_dry_tag}-${rlrc_target}.tar.gz")" || return 1
    if [ "$rlrc_sha1" != "$rlrc_sha2" ]; then
      echo "check-release-contract: live binary archive packaging not deterministic (${rlrc_sha1} != ${rlrc_sha2})" >&2
      return 1
    fi
    rm -rf -- "$rlrc_tmp" || return 1
    trap - EXIT INT TERM
    echo "check-release-contract: OK (${rlrc_mode} toolVersion=${src_ver}, workflow, binary[${rlrc_target}], and deterministic archive contract verified)"
    return 0
  fi

  if [ "$rlrc_mode" = "pre-release" ]; then
    echo "check-release-contract: OK (pre-release toolVersion=${src_ver}, workflow, SECURITY.md, and baseline contract verified)"
  else
    echo "check-release-contract: OK (release toolVersion=${src_ver}, CHANGELOG/README/SECURITY/workflow contract verified)"
  fi
}

run_self_tests() {
  self_script="$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")"
  live_repo_root="$(CDPATH='' cd -- "$(dirname -- "$1")/.." && pwd)"
  unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_COMMON_DIR

  st_root="$(mktemp -d)"
  st_cleanup() {
    rm -rf -- "$st_root"
  }
  trap st_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  st_os="$(uname -s)"
  st_arch="$(uname -m)"
  if [ "$st_os" = "Darwin" ] && [ "$st_arch" = "arm64" ]; then
    st_host_target="darwin-arm64"
    st_other_target="linux-x86_64"
  elif [ "$st_os" = "Linux" ] && [ "$st_arch" = "x86_64" ]; then
    st_host_target="linux-x86_64"
    st_other_target="darwin-arm64"
  else
    echo "check-release-contract --self-test: unsupported host platform ${st_os}/${st_arch}" >&2
    exit 1
  fi

  make_fixture_repo() {
    mfr_dir="$1"
    mfr_ver="$2"
    mkdir -p "${mfr_dir}/VandVCore" "${mfr_dir}/.github/workflows"
    git init -q "$mfr_dir"
    git -C "$mfr_dir" config user.name "Release Fixture"
    git -C "$mfr_dir" config user.email "release-fixture@example.invalid"
    git -C "$mfr_dir" config commit.gpgsign false
    cat <<EOF > "${mfr_dir}/VandVCore/Version.lean"
module

@[expose] public section

namespace VandVCore

def toolName : String := "vandv"

def toolVersion : String := "${mfr_ver}"

end VandVCore
EOF
    cat <<'EOF' > "${mfr_dir}/LICENSE"
MIT License
EOF
    cat <<'EOF' > "${mfr_dir}/README.md"
# vandv

Plain-English overview.
EOF
    cat <<'EOF' > "${mfr_dir}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |

Security fixes land on `main`.
EOF
    cat <<'EOF' > "${mfr_dir}/CHANGELOG.md"
# Changelog

## [Unreleased]

### Added

- Upcoming changes.

## [0.1.0] - 2026-12-26

### Added

- Signed cross-platform `vandv` binaries (`<= 10 MiB`, `< 20 ms` warm start) and `SHA256SUMS.txt`.

[0.1.0]: https://github.com/rbeauchamp/vandv/releases/tag/v0.1.0
EOF
    cp -- "${live_repo_root}/.github/workflows/release.yml" "${mfr_dir}/.github/workflows/release.yml"
    git -C "$mfr_dir" add -A
    git -C "$mfr_dir" commit -q -m "chore: baseline release fixture"
  }

  make_test_tarball() {
    mtt_stage="$1"
    mtt_out="$2"
    shift 2
    if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
      LC_ALL=C tar --format=ustar --numeric-owner --owner=0 --group=0 -C "$mtt_stage" -cf - "$@" | gzip -n > "$mtt_out"
    else
      LC_ALL=C COPYFILE_DISABLE=1 tar --format ustar --no-xattrs --no-fflags --no-acls --numeric-owner --uid 0 --gid 0 --uname "" --gname "" -C "$mtt_stage" -cf - "$@" | gzip -n > "$mtt_out"
    fi
  }

  write_notes_changelog() {
    wnc_path="$1"
    {
      printf '# Changelog\n\n## [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n'
      cat
    } > "$wnc_path"
  }

  expect_fail() {
    ef_label="$1"
    ef_expect="$2"
    shift 2
    ef_log="${st_root}/probe.log"
    ef_rc=0
    "$@" >"$ef_log" 2>&1 || ef_rc=$?
    if [ "$ef_rc" -eq 0 ]; then
      echo "check-release-contract --self-test FAILED (${ef_label}): expected non-zero exit" >&2
      exit 1
    fi
    if [ -n "$ef_expect" ] && ! grep -Fq -- "$ef_expect" "$ef_log"; then
      echo "check-release-contract --self-test FAILED (${ef_label}): expected '${ef_expect}', got:" >&2
      cat "$ef_log" >&2
      exit 1
    fi
  }

  expect_fail_in_repo() {
    efir_label="$1"
    efir_repo="$2"
    efir_expect="$3"
    shift 3
    ( cd "$efir_repo" && expect_fail "$efir_label" "$efir_expect" "$@" )
  }

  expect_wf_sed_fail() {
    ewf_dir="${st_root}/repo-${1}"
    ewf_label="$1"
    ewf_sed="$2"
    ewf_expect="$3"
    make_fixture_repo "$ewf_dir" "0.0.0-dev"
    sed "$ewf_sed" "${ewf_dir}/.github/workflows/release.yml" > "${ewf_dir}/wf.tmp"
    mv "${ewf_dir}/wf.tmp" "${ewf_dir}/.github/workflows/release.yml"
    expect_fail_in_repo "$ewf_label" "$ewf_dir" "$ewf_expect" "$self_script"
  }

  # 1. Unknown CLI args fail closed.
  expect_fail "unknown-flag" "usage:" "$self_script" --bogus-flag

  # 2. Live-repo checks on pre-release and release-prep fixtures.
  st_dev="${st_root}/repo-dev"
  make_fixture_repo "$st_dev" "0.0.0-dev"
  ( cd "$st_dev" && "$self_script" ) >/dev/null

  st_rel="${st_root}/repo-rel"
  make_fixture_repo "$st_rel" "0.1.0"
  ( cd "$st_rel" && "$self_script" ) >/dev/null

  # Missing CHANGELOG entry on release-prep version fails closed.
  st_bad_cl="${st_root}/repo-missing-cl"
  make_fixture_repo "$st_bad_cl" "0.2.0"
  expect_fail_in_repo "live-missing-changelog" "$st_bad_cl" "missing CHANGELOG.md section for v0.2.0" \
    "$self_script"

  # Invalid toolVersion fails closed.
  st_bad_ver="${st_root}/repo-bad-ver"
  make_fixture_repo "$st_bad_ver" "not-semver"
  expect_fail_in_repo "live-invalid-version" "$st_bad_ver" "must be 0.0.0-dev or canonical SemVer" \
    "$self_script"

  # Duplicate toolVersion fails closed.
  st_dup_ver="${st_root}/repo-dup-ver"
  make_fixture_repo "$st_dup_ver" "0.1.0"
  printf 'def toolVersion : String := "0.1.0"\n' >> "${st_dup_ver}/VandVCore/Version.lean"
  expect_fail_in_repo "live-dup-version" "$st_dup_ver" "expected single canonical toolVersion" \
    "$self_script"

  # Duplicate CHANGELOG version section fails closed.
  st_dup_cl="${st_root}/repo-dup-cl"
  make_fixture_repo "$st_dup_cl" "0.0.0-dev"
  cat <<'EOF' >> "${st_dup_cl}/CHANGELOG.md"

## [v0.1.0] - 2026-12-27

- Duplicate entry.
EOF
  expect_fail_in_repo "live-dup-changelog" "$st_dup_cl" "duplicate version section(s) in CHANGELOG.md" \
    "$self_script"

  # 3. Workflow structural/security negative probes.
  expect_wf_sed_fail "wf-pull-request-target" 's/^  push:/  pull_request_target:/' "must trigger strictly on push.tags"
  expect_wf_sed_fail "wf-unpinned-action" 's/actions\/checkout@[0-9a-f]\{40\}/actions\/checkout@v7/' "unpinned uses"
  expect_wf_sed_fail "wf-persist-creds" 's/persist-credentials: false/persist-credentials: true/' "must set persist-credentials: false"
  expect_wf_sed_fail "wf-missing-ci-call" 's/\.\/\.github\/workflows\/ci\.yml/\.\/\.github\/workflows\/other\.yml/' "unexpected reusable workflow job"
  expect_wf_sed_fail "wf-missing-annotated-tag-check" 's/git cat-file -t/echo skipped-cat-file/' "missing required check: git cat-file -t"

  st_wf="${st_root}/repo-wf-perms"
  make_fixture_repo "$st_wf" "0.0.0-dev"
  awk '{ if ($0 == "permissions: {}") { print "permissions:"; print "  contents: read" } else { print } }' \
    "${st_wf}/.github/workflows/release.yml" > "${st_wf}/wf.tmp"
  mv "${st_wf}/wf.tmp" "${st_wf}/.github/workflows/release.yml"
  expect_fail_in_repo "wf-top-perms" "$st_wf" "must declare top-level permissions: {}" "$self_script"

  st_wf="${st_root}/repo-wf-inject"
  make_fixture_repo "$st_wf" "0.0.0-dev"
  awk '{ print } /gh release create/ { print "          echo ${{ github.ref_name }}" }' \
    "${st_wf}/.github/workflows/release.yml" > "${st_wf}/wf.tmp"
  mv "${st_wf}/wf.tmp" "${st_wf}/.github/workflows/release.yml"
  expect_fail_in_repo "wf-run-interpolation" "$st_wf" "interpolates" "$self_script"

  st_wf="${st_root}/repo-wf-rogue-job"
  make_fixture_repo "$st_wf" "0.0.0-dev"
  cat <<'EOF' >> "${st_wf}/.github/workflows/release.yml"

  rogue-job:
    runs-on: ubuntu-24.04
    timeout-minutes: 5
    permissions:
      packages: write
    steps:
      - run: echo rogue
EOF
  expect_fail_in_repo "wf-rogue-extra-job" "$st_wf" "must define strictly 3 closed jobs" "$self_script"

  # 4. --verify-version positive & negative probes.
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel"

  # v-prefixed CHANGELOG heading also accepted.
  st_vcl="${st_root}/repo-v-heading"
  make_fixture_repo "$st_vcl" "0.1.0"
  sed 's/## \[0\.1\.0\]/## [v0.1.0]/' "${st_vcl}/CHANGELOG.md" > "${st_vcl}/cl.tmp"
  mv "${st_vcl}/cl.tmp" "${st_vcl}/CHANGELOG.md"
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_vcl"

  for bad_tag in "0.1.0" "v01.0.0" "v0.1" "v0.1.0-rc.1" "v0.1.0+meta" "v0.1.0 "; do
    expect_fail "bad-semver-${bad_tag}" "expected canonical SemVer tag" \
      "$self_script" --verify-version "$bad_tag" --repo-dir "$st_rel"
  done
  expect_fail "bad-semver-newline" "invalid SemVer tag" \
    "$self_script" --verify-version "v0.1.0${SCRIPT_NL}extra" --repo-dir "$st_rel"

  expect_fail "version-mismatch" "does not match tag '0.1.0'" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_dev"

  st_empty_cl="${st_root}/repo-empty-cl"
  make_fixture_repo "$st_empty_cl" "0.1.0"
  cat <<'EOF' > "${st_empty_cl}/CHANGELOG.md"
# Changelog

## [Unreleased]

## [0.1.0] - 2026-12-26

[0.1.0]: https://github.com/rbeauchamp/vandv/releases/tag/v0.1.0
EOF
  expect_fail "empty-changelog-section" "empty CHANGELOG.md section for v0.1.0" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_empty_cl"

  st_malformed_cl="${st_root}/repo-malformed-cl"
  make_fixture_repo "$st_malformed_cl" "0.1.0"
  sed 's/2026-12-26/TBD/' "${st_malformed_cl}/CHANGELOG.md" > "${st_malformed_cl}/cl.tmp"
  mv "${st_malformed_cl}/cl.tmp" "${st_malformed_cl}/CHANGELOG.md"
  expect_fail "malformed-changelog-heading" "malformed CHANGELOG.md heading" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_malformed_cl"

  st_baddate_cl="${st_root}/repo-baddate-cl"
  make_fixture_repo "$st_baddate_cl" "0.1.0"
  sed 's/2026-12-26/2026-02-30/' "${st_baddate_cl}/CHANGELOG.md" > "${st_baddate_cl}/cl.tmp"
  mv "${st_baddate_cl}/cl.tmp" "${st_baddate_cl}/CHANGELOG.md"
  expect_fail "invalid-calendar-date-changelog" "malformed CHANGELOG.md heading" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_baddate_cl"

  # Fenced code block containing ## [0.1.0] inside [Unreleased] is ignored.
  st_fence_cl="${st_root}/repo-fence-cl"
  make_fixture_repo "$st_fence_cl" "0.1.0"
  cat <<'EOF' > "${st_fence_cl}/CHANGELOG.md"
# Changelog

## [Unreleased]

```markdown
## [0.1.0] - 2026-12-26
```

## [0.1.0] - 2026-12-26

### Added

- Real release entry.
EOF
  ( cd "$st_fence_cl" && "$self_script" ) >/dev/null
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_fence_cl"

  # README static release badge parity (matching passes; stale, same-line mixed, and prerelease fail).
  st_badge="${st_root}/repo-badge"
  make_fixture_repo "$st_badge" "0.1.0"
  printf '[![Release](https://img.shields.io/badge/release-v0.1.0-blue)](https://github.com/rbeauchamp/vandv/releases/latest)\n' \
    >> "${st_badge}/README.md"
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_badge"

  sed 's/release-v0\.1\.0-blue/release-v0.0.9-blue/' "${st_badge}/README.md" > "${st_badge}/rm.tmp"
  mv "${st_badge}/rm.tmp" "${st_badge}/README.md"
  expect_fail "stale-readme-badge" "README.md static release badge does not match v0.1.0" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_badge"

  st_badge_same="${st_root}/repo-badge-sameline"
  make_fixture_repo "$st_badge_same" "0.1.0"
  printf '[![R1](https://img.shields.io/badge/release-v0.1.0-blue)](https://example.invalid) [![R2](https://img.shields.io/badge/release-v0.0.9-blue)](https://example.invalid)\n' \
    >> "${st_badge_same}/README.md"
  expect_fail "same-line-stale-badge" "README.md static release badge does not match v0.1.0" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_badge_same"

  st_badge_pre="${st_root}/repo-badge-prerelease"
  make_fixture_repo "$st_badge_pre" "0.1.0"
  printf '[![Release](https://img.shields.io/badge/release-v0.1.0-rc.1-blue)](https://example.invalid)\n' \
    >> "${st_badge_pre}/README.md"
  expect_fail "prerelease-readme-badge" "README.md static release badge does not match v0.1.0" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_badge_pre"

  # 4b. SECURITY.md Supported Versions positive & negative probes.
  st_sec_ok="${st_root}/repo-sec-ok"
  make_fixture_repo "$st_sec_ok" "0.2.0"
  cat <<'EOF' > "${st_sec_ok}/CHANGELOG.md"
# Changelog

## [Unreleased]

## [0.2.0] - 2027-01-01

- Minor release.
EOF
  # Version-agnostic Latest 0.x release / main passes on 0.2.0 (live and --verify-version).
  ( cd "$st_sec_ok" && "$self_script" ) >/dev/null
  "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_ok"

  # Matching pinned minor 0.2.x with older unsupported 0.1.x and < 0.2.0 passes.
  cat <<'EOF' > "${st_sec_ok}/SECURITY.md"
# Security Policy

```markdown
## Supported Versions
| `0.0.1` | Yes |
```

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `0.2.x` / `main` | Yes |
| `0.1.x` | No |
| `< 0.2.0` | No |
EOF
  ( cd "$st_sec_ok" && "$self_script" ) >/dev/null
  "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_ok"

  # Matching pinned patch v0.2.0 passes.
  cat <<'EOF' > "${st_sec_ok}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `v0.2.0` / `main` | Yes |
EOF
  "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_ok"

  # Stale pinned minor 0.1.x fails closed on v0.2.0 (live and --verify-version).
  st_sec_stale="${st_root}/repo-sec-stale"
  cp -R -- "$st_sec_ok" "$st_sec_stale"
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `0.1.x` / `main` | Yes |
EOF
  expect_fail_in_repo "live-stale-security-minor" "$st_sec_stale" "does not match v0.2.0" \
    "$self_script"
  expect_fail "verify-stale-security-minor" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Stale pinned patch v0.1.0 fails closed on v0.2.0.
  sed 's/0\.1\.x/v0.1.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-stale-security-patch" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Stale major wildcard 0.x fails closed on v1.0.0.
  st_sec_maj="${st_root}/repo-sec-major"
  make_fixture_repo "$st_sec_maj" "1.0.0"
  cat <<'EOF' > "${st_sec_maj}/CHANGELOG.md"
# Changelog

## [Unreleased]

## [1.0.0] - 2027-01-01

- Major release.
EOF
  expect_fail "verify-stale-security-major" "does not match v1.0.0" \
    "$self_script" --verify-version v1.0.0 --repo-dir "$st_sec_maj"

  # Prerelease pin in SECURITY.md fails closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `v0.2.0-rc.1` | Yes |
EOF
  expect_fail "verify-security-prerelease" "prerelease or build-metadata version token" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Underscore emphasis, uppercase V, and hyphen-prefixed tokens fail closed (zero lookbehind/lookahead bypass).
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| _0.1.x_ / `main` | Yes |
EOF
  expect_fail "verify-security-underscore-emph" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| __0.1.x__ / `main` | Yes |
EOF
  expect_fail "verify-security-double-underscore-emph" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `V0.1.x` / `main` | Yes |
EOF
  expect_fail "verify-security-uppercase-V" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `vandv-0.1.x` / `main` | Yes |
EOF
  expect_fail "verify-security-hyphen-prefix" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| 0\.1\.x / `main` | Yes |
EOF
  expect_fail "verify-security-escaped-dot" "forbidden raw HTML, numeric entity, or escaped version syntax" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| 0<span>.</span>1.x / `main` | Yes |
EOF
  expect_fail "verify-security-html-split-version" "forbidden raw HTML, numeric entity, or escaped version syntax" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Prose stale version (including underscore emphasis) under Supported Versions fails closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |

Only _0.1.x_ receives fixes.
EOF
  expect_fail "verify-security-prose-drift" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Unrecognized Supported cell values (:x:, Unsupported, No (EOL)) and drifted trailing columns on No rows fail closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |
| `0.2.x` | :x: |
EOF
  expect_fail "verify-security-unrecognized-cell-x" "unrecognized SECURITY.md Supported table value" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |
| `0.2.x` | No (EOL) |
EOF
  expect_fail "verify-security-unrecognized-cell-eol" "unrecognized SECURITY.md Supported table value" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported | Notes |
| :--- | :--- | :--- |
| Latest `0.x` release / `main` | Yes | Active |
| `0.1.x` | No | Upgrade to `0.1.1` |
EOF
  expect_fail "verify-security-no-trailing-col-drift" "does not match v0.2.0" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # No-row marking current release unsupported (exact, <=, < 0.3.0, >= 0.1.0, > 0.1.0, spanned range) and Yes-row > 0.2.0 fail closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |
| `0.2.x` | No |
EOF
  expect_fail "verify-security-no-current-minor" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  sed 's/0\.2\.x/<= 0.2.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-no-le-current" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  sed 's/<= 0\.2\.0/< 0.3.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-no-lt-higher" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  sed 's/< 0\.3\.0/>= 0.1.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-no-ge-older" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  sed 's/>= 0\.1\.0/> 0.1.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-no-gt-older" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  sed 's/> 0\.1\.0/0.1.0 - 0.3.0/' "${st_sec_stale}/SECURITY.md" > "${st_sec_stale}/sec.tmp"
  mv -- "${st_sec_stale}/sec.tmp" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-no-spanned-range" "marks current release v0.2.0 unsupported" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `> 0.2.0` | Yes |
EOF
  expect_fail "verify-security-yes-gt-current" "disallowed operator" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Closing ATX hashes (## Supported Versions ##) and Setext headings fail closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release / `main` | Yes |

## Supported Versions ##

| Version | Supported |
| :--- | :--- |
| `0.1.x` | Yes |
EOF
  expect_fail "verify-security-closing-hashes-heading" "malformed SECURITY.md heading" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

Supported Versions
------------------

| Version | Supported |
| :--- | :--- |
| `0.1.x` | Yes |
EOF
  expect_fail "verify-security-setext-heading" "malformed SECURITY.md Setext heading" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  # Zero Yes rows, missing section, duplicate section, malformed heading, invalid UTF-8, symlink, missing file, and pre-release pin all fail closed.
  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `0.1.x` | No |
EOF
  expect_fail "verify-security-no-yes-row" "must include at least one supported (Yes) row" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  printf '# Security Policy\n\nNo versions section here.\n' > "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-missing-section" "missing SECURITY.md section" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

##  Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release | Yes |
EOF
  expect_fail "verify-security-malformed-heading" "malformed SECURITY.md heading" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  cat <<'EOF' > "${st_sec_stale}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest `0.x` release | Yes |

## Supported Versions

| Latest `0.x` release | Yes |
EOF
  expect_fail "verify-security-dup-section" "duplicate SECURITY.md section" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  printf '# Security Policy\n\n## Supported Versions\n\n\377\376\n' > "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-invalid-utf8" "SECURITY.md is not valid UTF-8" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  mv -- "${st_sec_stale}/SECURITY.md" "${st_root}/external-security.md"
  ln -s "${st_root}/external-security.md" "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-symlink" "refusing symlink SECURITY.md" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"
  expect_fail_in_repo "live-security-symlink" "$st_sec_stale" "refusing symlink SECURITY.md" \
    "$self_script"

  rm -f -- "${st_sec_stale}/SECURITY.md"
  expect_fail "verify-security-missing" "missing or non-regular SECURITY.md" \
    "$self_script" --verify-version v0.2.0 --repo-dir "$st_sec_stale"

  st_sec_dev_pin="${st_root}/repo-sec-dev-pin"
  make_fixture_repo "$st_sec_dev_pin" "0.0.0-dev"
  cat <<'EOF' > "${st_sec_dev_pin}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `0.1.x` / `main` | Yes |
EOF
  expect_fail_in_repo "live-dev-security-pinned" "$st_sec_dev_pin" "pins concrete version" \
    "$self_script"

  for dev_no_expr in "< 1.0.0" "< 1.x" ">= 0.0.0"; do
    cat <<EOF > "${st_sec_dev_pin}/SECURITY.md"
# Security Policy

## Supported Versions

| Version | Supported |
| :--- | :--- |
| Latest \`0.x\` release / \`main\` | Yes |
| \`${dev_no_expr}\` | No |
EOF
    expect_fail_in_repo "live-dev-security-no-${dev_no_expr}" "$st_sec_dev_pin" "marks pre-release 0.x series unsupported" \
      "$self_script"
  done

  # 5. --extract-notes positive & negative probes.
  st_notes="${st_root}/extracted-notes.md"
  "$self_script" --extract-notes v0.1.0 --changelog "${st_rel}/CHANGELOG.md" --out "$st_notes"
  grep -Fq "Signed cross-platform \`vandv\` binaries" "$st_notes"
  if grep -Fq '[0.1.0]: https://' "$st_notes"; then
    echo "check-release-contract --self-test FAILED: link reference leaked into extracted notes" >&2
    exit 1
  fi

  st_html_cl="${st_root}/html-changelog.md"
  write_notes_changelog "$st_html_cl" <<'EOF'
<div>raw html</div>
EOF
  expect_fail "notes-raw-html" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_html_cl"

  st_p_users="Users"
  st_home_cl="${st_root}/home-changelog.md"
  write_notes_changelog "$st_home_cl" <<EOF
- Built under /${st_p_users}/alice/src
EOF
  expect_fail "notes-home-path" "forbidden machine-local home path" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_home_cl"

  # 6. --verify-binary positive & negative probes (isolated tool shims on PATH).
  st_bin_dir="${st_root}/fake-bin"
  st_shim_ok="${st_root}/shim-ok"
  mkdir -p "$st_bin_dir" "$st_shim_ok"
  st_fake_vandv="${st_bin_dir}/vandv"
  cat <<'EOF' > "$st_fake_vandv"
#!/bin/sh
set -eu
case "${1:-}" in
  --version)
    echo "vandv 0.1.0"
    ;;
  capabilities)
    echo '{"tool":"vandv","version":"0.1.0","commands":["run","status"]}'
    ;;
  *)
    exit 2
    ;;
esac
EOF
  chmod 0755 "$st_fake_vandv"

  cat <<'EOF' > "${st_shim_ok}/otool"
#!/bin/sh
case "${2:-}" in
  /*) ;;
  *) echo "shim otool: expected absolute binary path, got '${2:-}'" >&2; exit 1 ;;
esac
printf '%s:\n' "$2"
printf '\t/usr/lib/libc++.dylib (compatibility version 1.0.0, current version 1.0.0)\n'
printf '\t/usr/lib/libSystem.B.dylib (compatibility version 1.0.0, current version 1356.0.0)\n'
EOF
  cat <<'EOF' > "${st_shim_ok}/ldd"
#!/bin/sh
case "${1:-}" in
  /*) ;;
  *) echo "shim ldd: expected absolute binary path, got '${1:-}'" >&2; exit 1 ;;
esac
printf '\tlinux-vdso.so.1 (0x00007ffc00000000)\n'
printf '\tlibm.so.6 => /lib/x86_64-linux-gnu/libm.so.6 (0x00007f0000000000)\n'
printf '\tlibc.so.6 => /lib/x86_64-linux-gnu/libc.so.6 (0x00007f0000100000)\n'
printf '\t/lib64/ld-linux-x86-64.so.2 (0x00007f0000200000)\n'
EOF
  cat <<'EOF' > "${st_shim_ok}/nm"
#!/bin/sh
case "${2:-}" in
  /*) ;;
  *) echo "shim nm: expected absolute binary path, got '${2:-}'" >&2; exit 1 ;;
esac
printf '00000001004029a4 T _runtime_initialize_vandv_VandVCLI\n'
printf '0000000100160640 T _runtime_initialize_vandv_VandVCore_Version\n'
printf '00000001003a0bb8 T _runtime_initialize_vandv_VandVShell_Driver\n'
printf '000000010010a590 T _runtime_initialize_vandv__ffi_VandVFFI_Posix\n'
printf '000000010034e444 T _runtime_initialize_Init\n'
printf '0000000100350000 T _runtime_initialize_Std\n'
EOF
  chmod 0755 "${st_shim_ok}/otool" "${st_shim_ok}/ldd" "${st_shim_ok}/nm"

  PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary "$st_fake_vandv"
  ( cd "$st_rel" && PATH="${st_shim_ok}:${PATH}" "$self_script" --binary "$st_fake_vandv" ) >/dev/null

  expect_fail_in_repo "live-binary-wrong-version" "$st_dev" "does not match expected 'vandv 0.0.0-dev'" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --binary "$st_fake_vandv"

  expect_fail_in_repo "live-binary-missing" "$st_rel" "missing or non-regular vandv binary" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --binary "${st_root}/no-such-vandv"

  # Bare-filename PATH shadowing & leading-dash relative filenames (positive + negative).
  st_path_shadow="${st_root}/path-shadow"
  st_bare_cwd="${st_root}/bare-cwd"
  mkdir -p "$st_path_shadow" "$st_bare_cwd"

  cp -- "$st_fake_vandv" "${st_path_shadow}/mybin"
  cp -- "$st_fake_vandv" "${st_path_shadow}/failbin"
  cp -- "$st_fake_vandv" "${st_path_shadow}/onlyonpath"
  cat <<'EOF' > "${st_path_shadow}/goodbin"
#!/bin/sh
exit 99
EOF
  chmod 0755 "${st_path_shadow}/goodbin"

  cat <<'EOF' > "${st_bare_cwd}/mybin"
#!/bin/sh
set -eu
case "${1:-}" in
  --version) echo "vandv 9.9.9" ;;
  capabilities) echo '{"tool":"vandv","version":"9.9.9","commands":["run"]}' ;;
  *) exit 2 ;;
esac
EOF
  cat <<'EOF' > "${st_bare_cwd}/failbin"
#!/bin/sh
echo "local-failbin-ran" >&2
exit 99
EOF
  cp -- "$st_fake_vandv" "${st_bare_cwd}/goodbin"
  cp -- "$st_fake_vandv" "${st_bare_cwd}/-vandv-0.1.0"
  cp -- "${st_bare_cwd}/mybin" "${st_bare_cwd}/-vandv-bad"
  chmod 0755 "${st_bare_cwd}/mybin" "${st_bare_cwd}/failbin" "${st_bare_cwd}/goodbin" \
    "${st_bare_cwd}/-vandv-0.1.0" "${st_bare_cwd}/-vandv-bad"

  # Local mismatched/failing bare filename must NOT be masked by a valid binary earlier on PATH.
  expect_fail_in_repo "bare-path-shadow-verify-binary" "$st_bare_cwd" "does not match expected 'vandv 0.1.0'" \
    env PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-binary mybin "$st_host_target" v0.1.0
  expect_fail_in_repo "bare-path-shadow-verify-version" "$st_bare_cwd" "does not match expected 'vandv 0.1.0'" \
    env PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary mybin
  expect_fail_in_repo "bare-path-shadow-exit99" "$st_bare_cwd" "local-failbin-ran" \
    env PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-binary failbin "$st_host_target" v0.1.0
  expect_fail_in_repo "bare-missing-cwd-on-path" "$st_bare_cwd" "missing or non-regular vandv binary" \
    env PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-binary onlyonpath "$st_host_target" v0.1.0

  # Valid local bare filename must succeed even when a broken binary of the same name is earlier on PATH.
  ( cd "$st_bare_cwd" && PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-binary goodbin "$st_host_target" v0.1.0 )
  ( cd "$st_bare_cwd" && PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary goodbin )
  st_rel_bare="${st_root}/repo-rel-bare"
  make_fixture_repo "$st_rel_bare" "0.1.0"
  cp -- "$st_fake_vandv" "${st_rel_bare}/goodbin"
  chmod 0755 "${st_rel_bare}/goodbin"
  ( cd "$st_rel_bare" && PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --binary goodbin ) >/dev/null
  cp -- "${st_bare_cwd}/mybin" "${st_rel_bare}/mybin"
  chmod 0755 "${st_rel_bare}/mybin"
  expect_fail_in_repo "bare-path-shadow-live-binary" "$st_rel_bare" "does not match expected 'vandv 0.1.0'" \
    env PATH="${st_path_shadow}:${st_shim_ok}:${PATH}" "$self_script" --binary mybin

  # Leading-dash relative filenames resolve to absolute paths (never misparsed as flags by otool/ldd/nm).
  ( cd "$st_bare_cwd" && PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary -vandv-0.1.0 "$st_host_target" v0.1.0 )
  ( cd "$st_bare_cwd" && PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary -vandv-0.1.0 )
  ( cd "$st_bare_cwd" && "$self_script" --package -vandv-0.1.0 darwin-arm64 v0.1.0 "${st_root}/dist-dash" --repo-dir "$st_rel" --source-date-epoch 1766707200 )
  expect_fail_in_repo "leading-dash-wrong-version" "$st_bare_cwd" "does not match expected 'vandv 0.1.0'" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary -vandv-bad "$st_host_target" v0.1.0

  # Host/target mismatch fails closed.
  expect_fail "binary-host-mismatch" "does not match target" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_other_target" v0.1.0

  # Wrong binary --version fails closed.
  expect_fail "binary-wrong-version" "does not match expected 'vandv 0.2.0'" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.2.0

  # Oversized (> 10 MiB) binary fails closed.
  st_big_bin="${st_bin_dir}/vandv-big"
  dd if=/dev/zero of="$st_big_bin" bs=1 count=1 seek=10485760 >/dev/null 2>&1
  chmod 0755 "$st_big_bin"
  expect_fail "binary-oversize" "outside allowed range" \
    env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_big_bin" "$st_host_target" v0.1.0

  # Disallowed dynamic library fails closed.
  st_shim_badlib="${st_root}/shim-badlib"
  mkdir -p "$st_shim_badlib"
  cp -- "${st_shim_ok}/nm" "${st_shim_badlib}/nm"
  cat <<'EOF' > "${st_shim_badlib}/otool"
#!/bin/sh
printf '%s:\n' "$2"
printf '\t@rpath/libleanshared.dylib (compatibility version 0.0.0, current version 0.0.0)\n'
EOF
  cat <<'EOF' > "${st_shim_badlib}/ldd"
#!/bin/sh
printf '\tlibleanshared.so => /opt/lean/lib/libleanshared.so (0x00007f0000000000)\n'
EOF
  chmod 0755 "${st_shim_badlib}/otool" "${st_shim_badlib}/ldd"
  expect_fail "binary-bad-dynlib" "disallowed" \
    env PATH="${st_shim_badlib}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  make_nm_shim() {
    mns_dir="$1"
    mkdir -p "$mns_dir"
    cp -- "${st_shim_ok}/otool" "${st_shim_ok}/ldd" "$mns_dir/"
    cat > "${mns_dir}/nm"
    chmod 0755 "${mns_dir}/nm"
  }

  # Forbidden Lean / Lake / VandVAudit symbols, missing anchors, and non-zero nm all fail closed.
  st_shim_lean="${st_root}/shim-lean"
  make_nm_shim "$st_shim_lean" <<'EOF'
#!/bin/sh
printf '000000010034e444 T _runtime_initialize_Init\n0000000100160640 T _runtime_initialize_vandv_VandVCore_Version\n00000001003a0bb8 T _runtime_initialize_vandv_VandVShell_Driver\n00000001004029a4 T _runtime_initialize_vandv_VandVCLI\n000000010031e450 T _initialize_Lean\n'
EOF
  expect_fail "binary-lean-symbol" "forbidden non-Init/Std module initializer" \
    env PATH="${st_shim_lean}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  st_shim_lake="${st_root}/shim-lake"
  make_nm_shim "$st_shim_lake" <<'EOF'
#!/bin/sh
printf '000000010034e444 T _runtime_initialize_Init\n0000000100160640 T _runtime_initialize_vandv_VandVCore_Version\n00000001003a0bb8 T _runtime_initialize_vandv_VandVShell_Driver\n00000001004029a4 T _runtime_initialize_vandv_VandVCLI\n000000010031e450 T _initialize_Lake\n'
EOF
  expect_fail "binary-lake-symbol" "forbidden non-Init/Std module initializer" \
    env PATH="${st_shim_lake}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  st_shim_audit="${st_root}/shim-audit"
  make_nm_shim "$st_shim_audit" <<'EOF'
#!/bin/sh
printf '000000010034e444 T _runtime_initialize_Init\n0000000100160640 T _runtime_initialize_vandv_VandVCore_Version\n00000001003a0bb8 T _runtime_initialize_vandv_VandVShell_Driver\n00000001004029a4 T _runtime_initialize_vandv_VandVCLI\n000000010031e450 T _runtime_initialize_vandv_VandVAudit_Main\n'
EOF
  expect_fail "binary-audit-symbol" "forbidden non-Init/Std module initializer" \
    env PATH="${st_shim_audit}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  st_shim_empty="${st_root}/shim-empty"
  make_nm_shim "$st_shim_empty" <<'EOF'
#!/bin/sh
printf '0000000100000000 T _main\n'
EOF
  expect_fail "binary-missing-init" "missing Init module initializer" \
    env PATH="${st_shim_empty}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  st_shim_nocli="${st_root}/shim-nocli"
  make_nm_shim "$st_shim_nocli" <<'EOF'
#!/bin/sh
printf '000000010034e444 T _runtime_initialize_Init\n0000000100160640 T _runtime_initialize_vandv_VandVCore_Version\n00000001003a0bb8 T _runtime_initialize_vandv_VandVShell_Driver\n'
EOF
  expect_fail "binary-missing-cli-init" "missing VandVCLI module initializer" \
    env PATH="${st_shim_nocli}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  st_shim_nmfail="${st_root}/shim-nmfail"
  make_nm_shim "$st_shim_nmfail" <<'EOF'
#!/bin/sh
printf '00000001004029a4 T _runtime_initialize_vandv_VandVCLI\n'
exit 1
EOF
  expect_fail "binary-nm-nonzero" "nm -g failed" \
    env PATH="${st_shim_nmfail}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" v0.1.0

  # 7. --package determinism and --verify-checksums positive & negative probes.
  st_dist1="${st_root}/dist1"
  st_dist2="${st_root}/dist2"
  st_epoch="1766707200"

  "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "$st_dist1" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
  # Perturb source file mtimes before second packaging run to prove mtime clamping.
  TZ=UTC touch -t 202501010000.00 "$st_fake_vandv" "${st_rel}/LICENSE" "${st_rel}/README.md"
  "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "$st_dist2" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"

  st_sha1="$(sha256_of_file "${st_dist1}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  st_sha2="$(sha256_of_file "${st_dist2}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  if [ "$st_sha1" != "$st_sha2" ]; then
    echo "check-release-contract --self-test FAILED: tarball packaging not deterministic (${st_sha1} != ${st_sha2})" >&2
    exit 1
  fi

  "$self_script" --package "$st_fake_vandv" linux-x86_64 v0.1.0 "$st_dist1" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"

  # Swapped per-target .sha256 sidecar fails closed under --write.
  st_swap="${st_root}/dist-swap-sidecar"
  cp -R -- "$st_dist1" "$st_swap"
  cp -- "${st_swap}/vandv-v0.1.0-linux-x86_64.tar.gz.sha256" "${st_swap}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "swapped-sidecar-target" "does not bind strictly to vandv-v0.1.0-darwin-arm64.tar.gz" \
    "$self_script" --verify-checksums "$st_swap" v0.1.0 --write

  # Missing per-target .sha256 sidecar fails closed under --write.
  st_nosidecar="${st_root}/dist-missing-sidecar"
  cp -R -- "$st_dist1" "$st_nosidecar"
  rm -f -- "${st_nosidecar}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "missing-sidecar" "missing or non-regular per-target sha256" \
    "$self_script" --verify-checksums "$st_nosidecar" v0.1.0 --write

  "$self_script" --verify-checksums "$st_dist1" v0.1.0 --write >/dev/null
  "$self_script" --verify-checksums "$st_dist1" v0.1.0 >/dev/null

  # Archive with symlink entry (LICENSE -> /etc/hosts) fails closed.
  st_sym_arch="${st_root}/dist-symlink-entry"
  cp -R -- "$st_dist1" "$st_sym_arch"
  st_sym_stage="${st_root}/sym-archive-stage"
  mkdir -p "$st_sym_stage"
  ln -s /etc/hosts "${st_sym_stage}/LICENSE"
  printf '# vandv\n' > "${st_sym_stage}/README.md"
  printf '#!/bin/sh\necho ok\n' > "${st_sym_stage}/vandv"
  chmod 0644 "${st_sym_stage}/README.md"
  chmod 0755 "${st_sym_stage}/vandv"
  make_test_tarball "$st_sym_stage" "${st_sym_arch}/vandv-v0.1.0-darwin-arm64.tar.gz" LICENSE README.md vandv
  st_sym_sha="$(sha256_of_file "${st_sym_arch}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_sym_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_sym_arch}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  st_lin_sha="$(sha256_of_file "${st_sym_arch}/vandv-v0.1.0-linux-x86_64.tar.gz")"
  printf '%s  %s\n' "$st_lin_sha" "vandv-v0.1.0-linux-x86_64.tar.gz" > "${st_sym_arch}/vandv-v0.1.0-linux-x86_64.tar.gz.sha256"
  expect_fail "archive-symlink-entry" "refusing non-regular tar entry" \
    "$self_script" --verify-checksums "$st_sym_arch" v0.1.0 --write

  # Archive with non-executable vandv (0644) fails closed.
  st_mode_arch="${st_root}/dist-mode-entry"
  cp -R -- "$st_dist1" "$st_mode_arch"
  st_mode_stage="${st_root}/mode-archive-stage"
  mkdir -p "$st_mode_stage"
  printf 'MIT\n' > "${st_mode_stage}/LICENSE"
  printf '# vandv\n' > "${st_mode_stage}/README.md"
  printf '#!/bin/sh\necho ok\n' > "${st_mode_stage}/vandv"
  chmod 0644 "${st_mode_stage}/LICENSE" "${st_mode_stage}/README.md" "${st_mode_stage}/vandv"
  make_test_tarball "$st_mode_stage" "${st_mode_arch}/vandv-v0.1.0-darwin-arm64.tar.gz" LICENSE README.md vandv
  st_mode_sha="$(sha256_of_file "${st_mode_arch}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_mode_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_mode_arch}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  printf '%s  %s\n' "$st_lin_sha" "vandv-v0.1.0-linux-x86_64.tar.gz" > "${st_mode_arch}/vandv-v0.1.0-linux-x86_64.tar.gz.sha256"
  expect_fail "archive-nonexec-vandv" "tar entry vandv mode 0644 != 0755" \
    "$self_script" --verify-checksums "$st_mode_arch" v0.1.0 --write

  # Archive with non-normalized tar owner (uid != 0 or non-empty uname) fails closed.
  st_own_arch="${st_root}/dist-owner-entry"
  cp -R -- "$st_dist1" "$st_own_arch"
  st_own_stage="${st_root}/own-archive-stage"
  mkdir -p "$st_own_stage"
  printf 'MIT\n' > "${st_own_stage}/LICENSE"
  printf '# vandv\n' > "${st_own_stage}/README.md"
  printf '#!/bin/sh\necho ok\n' > "${st_own_stage}/vandv"
  chmod 0644 "${st_own_stage}/LICENSE" "${st_own_stage}/README.md"
  chmod 0755 "${st_own_stage}/vandv"
  if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
    LC_ALL=C tar --format=ustar --owner=1000 --group=1000 -C "$st_own_stage" -cf - LICENSE README.md vandv | gzip -n > "${st_own_arch}/vandv-v0.1.0-darwin-arm64.tar.gz"
  else
    LC_ALL=C COPYFILE_DISABLE=1 tar --format ustar --no-xattrs --no-fflags --no-acls --uid 1000 --gid 1000 --uname "alice" --gname "staff" -C "$st_own_stage" -cf - LICENSE README.md vandv | gzip -n > "${st_own_arch}/vandv-v0.1.0-darwin-arm64.tar.gz"
  fi
  st_own_sha="$(sha256_of_file "${st_own_arch}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_own_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_own_arch}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  printf '%s  %s\n' "$st_lin_sha" "vandv-v0.1.0-linux-x86_64.tar.gz" > "${st_own_arch}/vandv-v0.1.0-linux-x86_64.tar.gz.sha256"
  expect_fail "archive-non-normalized-owner" "non-normalized tar owner" \
    "$self_script" --verify-checksums "$st_own_arch" v0.1.0 --write

  # Tampered tarball fails checksum verification.
  st_tamper="${st_root}/dist-tamper"
  cp -R -- "$st_dist1" "$st_tamper"
  printf 'x' >> "${st_tamper}/vandv-v0.1.0-linux-x86_64.tar.gz"
  expect_fail "tampered-tarball" "" \
    "$self_script" --verify-checksums "$st_tamper" v0.1.0

  # Tampered SHA256SUMS.txt digest fails closed.
  st_badsum="${st_root}/dist-badsum"
  cp -R -- "$st_dist1" "$st_badsum"
  sed '1s/^[0-9a-f]\{64\}/0000000000000000000000000000000000000000000000000000000000000000/' \
    "${st_badsum}/SHA256SUMS.txt" > "${st_badsum}/s.tmp"
  mv "${st_badsum}/s.tmp" "${st_badsum}/SHA256SUMS.txt"
  expect_fail "tampered-sha256sums" "" \
    "$self_script" --verify-checksums "$st_badsum" v0.1.0

  # Missing sibling archive fails closed for release gate; documented end-user single-archive
  # --ignore-missing command verifies the downloaded platform archive and fails closed on tamper or 0 files.
  st_missing="${st_root}/dist-missing"
  cp -R -- "$st_dist1" "$st_missing"
  rm -f -- "${st_missing}/vandv-v0.1.0-linux-x86_64.tar.gz"
  expect_fail "missing-linux-archive" "missing or non-regular linux archive" \
    "$self_script" --verify-checksums "$st_missing" v0.1.0

  if [ "$st_os" = "Linux" ]; then
    ( cd -- "$st_missing" && sha256sum --check --strict --ignore-missing SHA256SUMS.txt >/dev/null )
    printf 'tamper' >> "${st_missing}/vandv-v0.1.0-darwin-arm64.tar.gz"
    expect_fail_in_repo "single-archive-tampered" "$st_missing" "" sha256sum --check --strict --ignore-missing SHA256SUMS.txt
    rm -f -- "${st_missing}/vandv-v0.1.0-darwin-arm64.tar.gz"
    expect_fail_in_repo "single-archive-zero-present" "$st_missing" "" sha256sum --check --strict --ignore-missing SHA256SUMS.txt
  else
    ( cd -- "$st_missing" && shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt >/dev/null )
    printf 'tamper' >> "${st_missing}/vandv-v0.1.0-darwin-arm64.tar.gz"
    expect_fail_in_repo "single-archive-tampered" "$st_missing" "" shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt
    rm -f -- "${st_missing}/vandv-v0.1.0-darwin-arm64.tar.gz"
    expect_fail_in_repo "single-archive-zero-present" "$st_missing" "" shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt
  fi

  # Stray unattested file in dist directory fails closed.
  st_stray="${st_root}/dist-stray"
  cp -R -- "$st_dist1" "$st_stray"
  printf 'stray\n' > "${st_stray}/unexpected.txt"
  expect_fail "stray-dist-file" "unexpected files in release directory" \
    "$self_script" --verify-checksums "$st_stray" v0.1.0

  # Archive containing unexpected file or AppleDouble entry fails closed.
  st_extra="${st_root}/dist-extra-entry"
  cp -R -- "$st_dist1" "$st_extra"
  st_bad_stage="${st_root}/bad-archive-stage"
  mkdir -p "$st_bad_stage"
  printf 'MIT\n' > "${st_bad_stage}/LICENSE"
  printf '# vandv\n' > "${st_bad_stage}/README.md"
  printf '#!/bin/sh\n' > "${st_bad_stage}/vandv"
  printf 'junk\n' > "${st_bad_stage}/._vandv"
  chmod -- 0644 "${st_bad_stage}/LICENSE" "${st_bad_stage}/README.md" "${st_bad_stage}/._vandv"
  chmod -- 0755 "${st_bad_stage}/vandv"
  make_test_tarball "$st_bad_stage" "${st_extra}/vandv-v0.1.0-darwin-arm64.tar.gz" LICENSE README.md vandv ._vandv
  expect_fail "appledouble-archive-entry" "AppleDouble metadata entry" \
    "$self_script" --verify-checksums "$st_extra" v0.1.0 --write

  # Symlink binary refused.
  ln -s "$st_fake_vandv" "${st_bin_dir}/vandv-link"
  expect_fail "symlink-binary" "refusing symlink vandv binary" \
    "$self_script" --package "${st_bin_dir}/vandv-link" darwin-arm64 v0.1.0 "${st_root}/dist-sym" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"

  # 8. Regression probes for Ruby option injection, '=' paths, if-! errexit suppression, and empty flags.
  # 8a. Leading-dash --verify-checksums directory must NOT inject Ruby -e options or bypass archive checks.
  st_inject_cwd="${st_root}/inject-cwd"
  st_inject_dir='-eBEGIN{puts("RUBY_"+"INJECTED");exit(0)}#'
  mkdir -p -- "${st_inject_cwd}/${st_inject_dir}"
  cp -- "${st_mode_arch}/vandv-v0.1.0-darwin-arm64.tar.gz" "${st_inject_cwd}/${st_inject_dir}/"
  cp -- "${st_mode_arch}/vandv-v0.1.0-linux-x86_64.tar.gz" "${st_inject_cwd}/${st_inject_dir}/"
  cp -- "${st_mode_arch}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256" "${st_inject_cwd}/${st_inject_dir}/"
  cp -- "${st_mode_arch}/vandv-v0.1.0-linux-x86_64.tar.gz.sha256" "${st_inject_cwd}/${st_inject_dir}/"
  expect_fail_in_repo "ruby-option-injection-dist" "$st_inject_cwd" "tar entry vandv mode 0644 != 0755" \
    "$self_script" --verify-checksums "$st_inject_dir" v0.1.0 --write
  if grep -Fq "RUBY_INJECTED" "${st_root}/probe.log"; then
    echo "check-release-contract --self-test FAILED: Ruby -e option injection executed" >&2
    exit 1
  fi

  # Valid leading-dash --verify-checksums directory passes cleanly.
  cp -R -- "$st_dist1" "${st_inject_cwd}/-dist-valid"
  ( cd -- "$st_inject_cwd" && "$self_script" --verify-checksums "-dist-valid" v0.1.0 ) >/dev/null

  # Leading-dash relative TMPDIR does not trigger Ruby option injection in validate_notes_hygiene.
  st_rel_tmp_cwd="${st_root}/rel-tmp-cwd"
  mkdir -p -- "${st_rel_tmp_cwd}/-eBEGIN{exit(0)}#"
  ( cd -- "$st_rel_tmp_cwd" && TMPDIR="-eBEGIN{exit(0)}#" "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" )
  expect_fail_in_repo "leading-dash-tmpdir-html" "$st_rel_tmp_cwd" "forbidden raw HTML" \
    env TMPDIR="-eBEGIN{exit(0)}#" "$self_script" --extract-notes v0.1.0 --changelog "$st_html_cl"

  # 8b. '='-containing directory and changelog paths must NOT be parsed as awk variable assignments.
  st_eq_repo="${st_root}/a=b"
  make_fixture_repo "$st_eq_repo" "0.1.0"
  ( cd -- "$st_root" && "$self_script" --verify-version v0.1.0 --repo-dir "a=b" )
  ( cd -- "$st_root" && "$self_script" --extract-notes v0.1.0 --changelog "a=b/CHANGELOG.md" ) >/dev/null
  ( cd -- "$st_eq_repo" && "$self_script" ) >/dev/null
  expect_fail_in_repo "eq-path-wrong-tag" "$st_root" "does not match tag '0.2.0'" \
    "$self_script" --verify-version v0.2.0 --repo-dir "a=b"

  # 8c. Symlinked or missing CHANGELOG.md under --verify-version (if ! callee) must fail closed.
  st_sym_cl="${st_root}/repo-sym-changelog"
  make_fixture_repo "$st_sym_cl" "0.1.0"
  mv -- "${st_sym_cl}/CHANGELOG.md" "${st_root}/external-changelog.md"
  ln -s "${st_root}/external-changelog.md" "${st_sym_cl}/CHANGELOG.md"
  expect_fail "verify-version-symlink-changelog" "refusing symlink CHANGELOG.md" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_sym_cl"
  expect_fail_in_repo "live-symlink-changelog" "$st_sym_cl" "refusing symlink CHANGELOG.md" \
    "$self_script"

  st_miss_cl="${st_root}/repo-missing-changelog-file"
  make_fixture_repo "$st_miss_cl" "0.1.0"
  rm -f -- "${st_miss_cl}/CHANGELOG.md"
  expect_fail "verify-version-missing-changelog-file" "missing or non-regular CHANGELOG.md" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_miss_cl"

  # 8d. Explicitly passed empty flag values must fail closed (never silently fall back or skip checks).
  expect_fail_in_repo "empty-live-binary-flag" "$st_rel" "requires a non-empty value" \
    "$self_script" --binary ""
  expect_fail "empty-verify-version-binary-flag" "requires a non-empty value" \
    "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary ""
  expect_fail "empty-verify-version-repo-dir-flag" "requires a non-empty value" \
    "$self_script" --verify-version v0.1.0 --repo-dir ""
  expect_fail "empty-extract-notes-out-flag" "requires a non-empty value" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_rel}/CHANGELOG.md" --out ""
  expect_fail "empty-extract-notes-changelog-flag" "requires a non-empty value" \
    "$self_script" --extract-notes v0.1.0 --changelog ""
  expect_fail "empty-package-epoch-flag" "requires a non-empty value" \
    "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-empty-ep" \
    --repo-dir "$st_rel" --source-date-epoch ""
  expect_fail "empty-package-repo-dir-flag" "requires a non-empty value" \
    "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-empty-rd" \
    --repo-dir ""

  # 8e. Unterminated trailing lines in .sha256 sidecars / SHA256SUMS.txt and unescaped dot tag mismatch fail closed.
  st_dist_raw="${st_root}/dist-raw-sidecars"
  "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "$st_dist_raw" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
  "$self_script" --package "$st_fake_vandv" linux-x86_64 v0.1.0 "$st_dist_raw" \
    --repo-dir "$st_rel" --source-date-epoch "$st_epoch"

  st_sc_garb="${st_root}/dist-sidecar-unterm-garbage"
  cp -R -- "$st_dist_raw" "$st_sc_garb"
  printf 'INJECTED GARBAGE NO NEWLINE' >> "${st_sc_garb}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "sidecar-unterminated-garbage" "must be non-empty and end with a single LF newline" \
    "$self_script" --verify-checksums "$st_sc_garb" v0.1.0 --write

  st_sc_valid2="${st_root}/dist-sidecar-unterm-valid"
  cp -R -- "$st_dist_raw" "$st_sc_valid2"
  st_dar_sha="$(sha256_of_file "${st_sc_valid2}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s' "$st_dar_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" >> "${st_sc_valid2}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "sidecar-unterminated-valid-line" "must be non-empty and end with a single LF newline" \
    "$self_script" --verify-checksums "$st_sc_valid2" v0.1.0 --write

  st_sum_garb="${st_root}/dist-sums-unterm-garbage"
  cp -R -- "$st_dist1" "$st_sum_garb"
  printf 'INJECTED GARBAGE NO NEWLINE' >> "${st_sum_garb}/SHA256SUMS.txt"
  expect_fail "sha256sums-unterminated-garbage" "must be non-empty and end with a single LF newline" \
    "$self_script" --verify-checksums "$st_sum_garb" v0.1.0

  st_sum_valid3="${st_root}/dist-sums-unterm-valid3"
  cp -R -- "$st_dist1" "$st_sum_valid3"
  printf '%s  %s' "$st_dar_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" >> "${st_sum_valid3}/SHA256SUMS.txt"
  expect_fail "sha256sums-unterminated-third-valid" "must be non-empty and end with a single LF newline" \
    "$self_script" --verify-checksums "$st_sum_valid3" v0.1.0

  st_sum_dot="${st_root}/dist-sums-unescaped-dot"
  cp -R -- "$st_dist1" "$st_sum_dot"
  sed '1s/v0\.1\.0/v0X1X0/' "${st_sum_dot}/SHA256SUMS.txt" > "${st_sum_dot}/s.tmp"
  mv -- "${st_sum_dot}/s.tmp" "${st_sum_dot}/SHA256SUMS.txt"
  expect_fail "sha256sums-unescaped-dot-tag" "does not bind strictly to vandv-v0.1.0-darwin-arm64.tar.gz" \
    "$self_script" --verify-checksums "$st_sum_dot" v0.1.0

  # 8f. Trailing raw bytes or concatenated second gzip members after a valid archive stream fail closed.
  st_tr_garb="${st_root}/dist-trailing-garbage"
  cp -R -- "$st_dist_raw" "$st_tr_garb"
  printf 'TRAILING_GARBAGE' >> "${st_tr_garb}/vandv-v0.1.0-darwin-arm64.tar.gz"
  st_tr_sha="$(sha256_of_file "${st_tr_garb}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_tr_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_tr_garb}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "archive-trailing-garbage" "trailing bytes or concatenated gzip member" \
    "$self_script" --verify-checksums "$st_tr_garb" v0.1.0 --write

  st_tr_nul="${st_root}/dist-trailing-nul"
  cp -R -- "$st_dist_raw" "$st_tr_nul"
  printf '\0' >> "${st_tr_nul}/vandv-v0.1.0-darwin-arm64.tar.gz"
  st_nul_sha="$(sha256_of_file "${st_tr_nul}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_nul_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_tr_nul}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "archive-trailing-single-nul" "trailing bytes or concatenated gzip member" \
    "$self_script" --verify-checksums "$st_tr_nul" v0.1.0 --write

  st_tr_big="${st_root}/dist-trailing-large"
  cp -R -- "$st_dist_raw" "$st_tr_big"
  dd if=/dev/zero bs=1024 count=8 >> "${st_tr_big}/vandv-v0.1.0-darwin-arm64.tar.gz" 2>/dev/null
  st_big_sha="$(sha256_of_file "${st_tr_big}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_big_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_tr_big}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "archive-trailing-large" "trailing bytes or concatenated gzip member" \
    "$self_script" --verify-checksums "$st_tr_big" v0.1.0 --write

  st_tr_concat="${st_root}/dist-concat-gzip"
  cp -R -- "$st_dist_raw" "$st_tr_concat"
  st_m2_stage="${st_root}/member2-stage"
  mkdir -p "$st_m2_stage"
  printf 'smuggled\n' > "${st_m2_stage}/payload.txt"
  make_test_tarball "$st_m2_stage" "${st_m2_stage}/m2.tar.gz" payload.txt
  cat -- "${st_m2_stage}/m2.tar.gz" >> "${st_tr_concat}/vandv-v0.1.0-darwin-arm64.tar.gz"
  st_cc_sha="$(sha256_of_file "${st_tr_concat}/vandv-v0.1.0-darwin-arm64.tar.gz")"
  printf '%s  %s\n' "$st_cc_sha" "vandv-v0.1.0-darwin-arm64.tar.gz" > "${st_tr_concat}/vandv-v0.1.0-darwin-arm64.tar.gz.sha256"
  expect_fail "archive-concatenated-gzip-member" "trailing bytes or concatenated gzip member" \
    "$self_script" --verify-checksums "$st_tr_concat" v0.1.0 --write

  # 8g. Multiline LF/CRLF and scalar-bound negative/positive probes across all CLI modes.
  st_crlf="${SCRIPT_CR}${SCRIPT_NL}"
  for bad_ep in "1766707200${SCRIPT_NL}9999" "1766707200${st_crlf}" "1766707200${SCRIPT_CR}" "01766707200" "-1" "1766707200abc" "8589934592" "999999999999999999999999999999"; do
    expect_fail "bad-epoch" "invalid SOURCE_DATE_EPOCH" \
      "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-bad-ep" \
      --repo-dir "$st_rel" --source-date-epoch "$bad_ep"
  done
  "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-epoch0" \
    --repo-dir "$st_rel" --source-date-epoch 0

  for ml_sep in "$SCRIPT_NL" "$st_crlf" "$SCRIPT_CR"; do
    expect_fail "verify-version-ml-tag" "invalid SemVer tag" \
      "$self_script" --verify-version "v0.1.0${ml_sep}extra" --repo-dir "$st_rel"
    expect_fail "verify-version-ml-repo" "invalid repository directory path" \
      "$self_script" --verify-version v0.1.0 --repo-dir "${st_rel}${ml_sep}extra"
    expect_fail "verify-version-ml-bin" "invalid vandv binary path" \
      "$self_script" --verify-version v0.1.0 --repo-dir "$st_rel" --binary "${st_fake_vandv}${ml_sep}extra"
    expect_fail "verify-binary-ml-bin" "invalid vandv binary path" \
      env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "${st_fake_vandv}${ml_sep}x" "$st_host_target" v0.1.0
    expect_fail "verify-binary-ml-target" "invalid release target" \
      env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "${st_host_target}${ml_sep}x" v0.1.0
    expect_fail "verify-binary-ml-tag" "invalid SemVer tag" \
      env PATH="${st_shim_ok}:${PATH}" "$self_script" --verify-binary "$st_fake_vandv" "$st_host_target" "v0.1.0${ml_sep}x"
    expect_fail "package-ml-bin" "invalid vandv binary path" \
      "$self_script" --package "${st_fake_vandv}${ml_sep}x" darwin-arm64 v0.1.0 "${st_root}/dist-ml" --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
    expect_fail "package-ml-target" "invalid release target" \
      "$self_script" --package "$st_fake_vandv" "darwin-arm64${ml_sep}x" v0.1.0 "${st_root}/dist-ml" --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
    expect_fail "package-ml-tag" "invalid SemVer tag" \
      "$self_script" --package "$st_fake_vandv" darwin-arm64 "v0.1.0${ml_sep}x" "${st_root}/dist-ml" --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
    expect_fail "package-ml-outdir" "invalid output directory" \
      "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-ml${ml_sep}x" --repo-dir "$st_rel" --source-date-epoch "$st_epoch"
    expect_fail "package-ml-repo" "invalid repository directory path" \
      "$self_script" --package "$st_fake_vandv" darwin-arm64 v0.1.0 "${st_root}/dist-ml" --repo-dir "${st_rel}${ml_sep}x" --source-date-epoch "$st_epoch"
  done

  # 8h. Unified CommonMark §4.5 fenced code block & §6.1 inline code span positive/negative probes.
  # Backtick-in-info-string inline triple-backtick span MUST NOT open a fence and hide raw HTML.
  st_cm_cl="${st_root}/cm-probe.md"
  write_notes_changelog "$st_cm_cl" <<'EOF'
```foo```
<div>smuggled after inline triple-backtick span</div>
EOF
  expect_fail "cm-inline-triple-backtick-not-fence" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
```foo``` <div>same-line raw html</div>
EOF
  expect_fail "cm-inline-triple-backtick-same-line-html" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  # Inline triple-backtick span in [Unreleased] MUST NOT open a fence to swallow headings or hide duplicates.
  st_cm_repo="${st_root}/repo-cm-inline-fence"
  make_fixture_repo "$st_cm_repo" "0.1.0"
  cat <<'EOF' > "${st_cm_repo}/CHANGELOG.md"
# Changelog

## [Unreleased]

```inline-span```

## [0.1.0] - 2026-12-26

- Real entry visible after inline triple-backtick span.
EOF
  ( cd "$st_cm_repo" && "$self_script" ) >/dev/null
  "$self_script" --verify-version v0.1.0 --repo-dir "$st_cm_repo"

  cat <<'EOF' >> "${st_cm_repo}/CHANGELOG.md"

## [v0.1.0] - 2026-12-27

- Duplicate entry after inline triple-backtick span.
EOF
  expect_fail_in_repo "cm-inline-triple-backtick-dup-baseline" "$st_cm_repo" "duplicate version section(s) in CHANGELOG.md" \
    "$self_script"
  expect_fail "cm-inline-triple-backtick-dup-extract" "duplicate CHANGELOG.md section for v0.1.0" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_cm_repo}/CHANGELOG.md"

  # Unconditional non-fenced raw HTML / angle-bracket / comment-closer rejection (zero inline exemption):
  # inline backticks, multiline links, GFM table pipes, HTML block interruptions, quoted attrs, CDATA, PIs, & autolinks all fail closed.
  while IFS= read -r cm_case; do
    [ -n "$cm_case" ] || continue
    printf '%s\n' "$cm_case" | write_notes_changelog "$st_cm_cl"
    expect_fail "cm-unconditional-reject" "forbidden raw HTML" \
      "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"
  done <<'EOF'
``a``` <div>exact-run-length-bypass</div> `
``` `` <div>exact-run-length-bypass</div> `
\`<div>escaped-opening-backtick</div>`
`<div>backtick-not-exempt</div>`
- Hello <img alt="1<2" src="x">
- Hello <![CDATA[1<2]]>
- Hello <?xml version="1.0"?>
- Hello <script data-x="`">alert(1)</script>` (1 < 2)
- Note <!-- hidden comment -->
- Stray closer --> and --!>
- See <https://github.com/rbeauchamp/vandv>
> <div
| `a | <div>SMUGGLED</div> | b` |
- [click](https://example.com/`foo) <div>SMUGGLED</div> `
- [click](https://example.com "a ` title") <div>SMUGGLED</div> `
EOF

  write_notes_changelog "$st_cm_cl" <<'EOF'
Hello `open
<div>SMUGGLED RAW HTML</div> `
EOF
  expect_fail "cm-html-block-interrupt-div" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
Hello `open
<!-- SMUGGLED HTML COMMENT --> `
EOF
  expect_fail "cm-html-block-interrupt-comment" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
foo `bar
baz ` <div>cross-line-parity-flip</div> ` qux
EOF
  expect_fail "cm-cross-line-parity-flip" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
[click
  here](https://example.com/`foo) <div>SMUGGLED</div> `
EOF
  expect_fail "cm-multiline-link-label" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
[click](
https://example.com/`foo) <div>SMUGGLED</div> `
EOF
  expect_fail "cm-multiline-link-dest" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
[click](https://example.com
"a ` title") <div>SMUGGLED</div> `
EOF
  expect_fail "cm-multiline-link-title" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
Hello <img
src="x">
EOF
  expect_fail "cm-multiline-html-tag" "forbidden raw HTML" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  # Indented / list-contained / blockquote fences, indented closing fences, and unclosed fences fail closed.
  write_notes_changelog "$st_cm_cl" <<'EOF'
- item
  ```
<script>alert(1)</script>
  ```
EOF
  expect_fail "cm-list-indented-fence" "indented or container-embedded fenced code block not allowed" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  st_cl_ind="${st_root}/repo-cl-indented-fence"
  make_fixture_repo "$st_cl_ind" "0.0.0-dev"
  cat <<'EOF' > "${st_cl_ind}/CHANGELOG.md"
# Changelog

## [Unreleased]

- item
  ```
## [0.1.0] - 2026-12-26
  ```
EOF
  expect_fail_in_repo "cl-list-indented-fence-baseline" "$st_cl_ind" "indented or container-embedded fenced code block not allowed" \
    "$self_script"

  write_notes_changelog "$st_cm_cl" <<'EOF'
> ```html
> <div>blockquote fence</div>
> ```
EOF
  expect_fail "cm-blockquote-fence" "indented or container-embedded fenced code block not allowed" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
```markdown
safe
  ```
<script>alert(1)</script>
```
EOF
  expect_fail "cm-indented-closing-fence" "indented closing code fence not allowed" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  write_notes_changelog "$st_cm_cl" <<'EOF'
```markdown
<div>inside unclosed fence</div>
EOF
  expect_fail "cm-unclosed-fence" "unclosed fenced code block" \
    "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl"

  # CommonMark §4.2 ATX H1/H2 whitespace boundaries & non-canonical heading rejection.
  st_h2ws="${st_root}/repo-h2-ws"
  make_fixture_repo "$st_h2ws" "0.0.0-dev"
  printf '# Changelog\n\n## [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n- Current release.\n\n##\t[0.0.9] - 2026-12-20\n\n- Older release.\n' > "${st_h2ws}/CHANGELOG.md"
  expect_fail_in_repo "cl-tab-h2-baseline" "$st_h2ws" "malformed CHANGELOG.md heading" "$self_script"
  st_tab_notes="${st_root}/tab-notes.md"
  "$self_script" --extract-notes v0.1.0 --changelog "${st_h2ws}/CHANGELOG.md" --out "$st_tab_notes"
  if grep -Fq "Older release." "$st_tab_notes"; then
    echo "check-release-contract --self-test FAILED: tab-separated H2 failed to terminate section capture" >&2
    exit 1
  fi
  expect_fail "cl-tab-h2-target" "malformed CHANGELOG.md heading" \
    "$self_script" --extract-notes v0.0.9 --changelog "${st_h2ws}/CHANGELOG.md"

  printf '# Changelog\n\n## [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n- Current release.\n\n# Appendix\n\n- After H1.\n' > "${st_h2ws}/h1.md"
  st_h1_notes="${st_root}/h1-notes.md"
  "$self_script" --extract-notes v0.1.0 --changelog "${st_h2ws}/h1.md" --out "$st_h1_notes"
  if grep -Fq "After H1." "$st_h1_notes"; then
    echo "check-release-contract --self-test FAILED: ATX H1 failed to terminate section capture" >&2
    exit 1
  fi

  printf '# Changelog\n\n##  [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n- Item.\n' > "${st_h2ws}/CHANGELOG.md"
  expect_fail_in_repo "cl-multispace-unreleased" "$st_h2ws" "malformed CHANGELOG.md heading" "$self_script"

  printf '# Changelog\n\n## [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n- First.\n\n##  [0.1.0] - 2026-12-27\n\n- Dup.\n' > "${st_h2ws}/CHANGELOG.md"
  expect_fail_in_repo "cl-multispace-dup-baseline" "$st_h2ws" "malformed CHANGELOG.md heading" "$self_script"
  expect_fail "cl-multispace-dup-extract" "malformed CHANGELOG.md heading" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_h2ws}/CHANGELOG.md"

  # Positive checks: `<= 10 MiB`, `< 20 ms`, prose comparisons, Markdown links, bare URLs,
  # inline backticks without HTML, and column-0 3-backtick/4-backtick/tilde fences containing HTML pass cleanly.
  write_notes_changelog "$st_cm_cl" <<'EOF'
- Supports `vandv` binaries (`<= 10 MiB`, `< 20 ms` warm start), a < b, x <= 10, ```inline-triple```, [vandv](https://github.com/rbeauchamp/vandv), and https://github.com/rbeauchamp/vandv.

```html
<!-- comment inside 3-backtick fence -->
<div>safe inside fence</div>
```

````markdown
```html
<!-- comment inside 4-backtick fence -->
  ```
<div>safe inside nested fence</div>
```
````

~~~text
```
<div>safe inside tilde fence</div>
~~~
EOF
  "$self_script" --extract-notes v0.1.0 --changelog "$st_cm_cl" >/dev/null

  # Changelog baseline: fenced-only [Unreleased], duplicate [Unreleased], leap-year dates, CR control char, symlink --out.
  st_cl_base="${st_root}/repo-cl-edge"
  make_fixture_repo "$st_cl_base" "0.0.0-dev"
  cat <<'EOF' > "${st_cl_base}/CHANGELOG.md"
# Changelog

```markdown
## [Unreleased]
```

## [0.1.0] - 2024-02-29

- Leap day release.
EOF
  expect_fail_in_repo "cl-fenced-only-unreleased" "$st_cl_base" "must include \"## [Unreleased]\"" \
    "$self_script"
  "$self_script" --extract-notes v0.1.0 --changelog "${st_cl_base}/CHANGELOG.md" >/dev/null

  cat <<'EOF' > "${st_cl_base}/CHANGELOG.md"
# Changelog

## [Unreleased]

## [Unreleased]

## [0.1.0] - 2025-02-29

- Invalid non-leap day.
EOF
  expect_fail_in_repo "cl-dup-unreleased" "$st_cl_base" "duplicate CHANGELOG.md section for [Unreleased]" \
    "$self_script"
  expect_fail "cl-non-leap-day" "malformed CHANGELOG.md heading" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_cl_base}/CHANGELOG.md"

  printf '# Changelog%s\n## [Unreleased]\n\n## [0.1.0] - 2026-12-26\n\n- crlf\n' "$SCRIPT_CR" > "${st_root}/cr-changelog.md"
  expect_fail "cl-cr-control-char" "forbidden ASCII control character" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_root}/cr-changelog.md"

  ln -s "${st_root}/sym-target.md" "${st_root}/notes-out-link.md"
  expect_fail "extract-notes-symlink-out" "refusing symlink notes output path" \
    "$self_script" --extract-notes v0.1.0 --changelog "${st_rel}/CHANGELOG.md" --out "${st_root}/notes-out-link.md"

  echo "check-release-contract --self-test: OK"
}

require_nonempty_flag_value() {
  rnfv_flag="$1"
  rnfv_val="$2"
  if [ -z "$rnfv_val" ]; then
    echo "check-release-contract: ${rnfv_flag} requires a non-empty value" >&2
    exit 2
  fi
}

if [ "$#" -eq 0 ]; then
  run_live_repo_check 0 ""
  exit 0
fi

case "$1" in
  --binary)
    if [ "$#" -ne 2 ]; then
      usage
      exit 2
    fi
    require_nonempty_flag_value "--binary" "$2"
    run_live_repo_check 1 "$2"
    ;;
  --self-test)
    if [ "$#" -ne 1 ]; then
      usage
      exit 2
    fi
    run_self_tests "$0"
    ;;
  --verify-version)
    shift
    if [ "$#" -lt 1 ]; then
      usage
      exit 2
    fi
    arg_tag="$1"
    shift
    arg_repo_dir="."
    arg_binary_set=0
    arg_binary=""
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --repo-dir)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--repo-dir" "$2"
          arg_repo_dir="$2"
          shift 2
          ;;
        --binary)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--binary" "$2"
          arg_binary_set=1
          arg_binary="$2"
          shift 2
          ;;
        *)
          usage
          exit 2
          ;;
      esac
    done
    verify_version_parity "$arg_tag" "$arg_repo_dir" "$arg_binary_set" "$arg_binary"
    ;;
  --extract-notes)
    shift
    if [ "$#" -lt 1 ]; then
      usage
      exit 2
    fi
    arg_tag="$1"
    shift
    arg_changelog="CHANGELOG.md"
    arg_out_mode="stdout"
    arg_out=""
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --changelog)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--changelog" "$2"
          arg_changelog="$2"
          shift 2
          ;;
        --out)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--out" "$2"
          arg_out_mode="file"
          arg_out="$2"
          shift 2
          ;;
        *)
          usage
          exit 2
          ;;
      esac
    done
    extract_changelog_notes "$arg_tag" "$arg_changelog" "$arg_out_mode" "$arg_out"
    ;;
  --verify-binary)
    if [ "$#" -ne 4 ]; then
      usage
      exit 2
    fi
    require_nonempty_flag_value "--verify-binary <binary>" "$2"
    require_nonempty_flag_value "--verify-binary <target>" "$3"
    require_nonempty_flag_value "--verify-binary <tag>" "$4"
    verify_release_binary "$2" "$3" "$4"
    ;;
  --package)
    shift
    if [ "$#" -lt 4 ]; then
      usage
      exit 2
    fi
    arg_bin="$1"
    arg_target="$2"
    arg_tag="$3"
    arg_out_dir="$4"
    require_nonempty_flag_value "--package <binary>" "$arg_bin"
    require_nonempty_flag_value "--package <target>" "$arg_target"
    require_nonempty_flag_value "--package <tag>" "$arg_tag"
    require_nonempty_flag_value "--package <out-dir>" "$arg_out_dir"
    shift 4
    arg_repo_dir="."
    arg_epoch_set=0
    arg_epoch=""
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --repo-dir)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--repo-dir" "$2"
          arg_repo_dir="$2"
          shift 2
          ;;
        --source-date-epoch)
          [ "$#" -ge 2 ] || { usage; exit 2; }
          require_nonempty_flag_value "--source-date-epoch" "$2"
          arg_epoch_set=1
          arg_epoch="$2"
          shift 2
          ;;
        *)
          usage
          exit 2
          ;;
      esac
    done
    package_release_archive "$arg_bin" "$arg_target" "$arg_tag" "$arg_out_dir" "$arg_repo_dir" "$arg_epoch_set" "$arg_epoch"
    ;;
  --verify-checksums)
    shift
    if [ "$#" -lt 2 ]; then
      usage
      exit 2
    fi
    arg_dist="$1"
    arg_tag="$2"
    require_nonempty_flag_value "--verify-checksums <dist-dir>" "$arg_dist"
    require_nonempty_flag_value "--verify-checksums <tag>" "$arg_tag"
    shift 2
    arg_write=0
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --write)
          arg_write=1
          shift
          ;;
        *)
          usage
          exit 2
          ;;
      esac
    done
    verify_release_checksums "$arg_dist" "$arg_tag" "$arg_write"
    ;;
  *)
    usage
    exit 2
    ;;
esac
