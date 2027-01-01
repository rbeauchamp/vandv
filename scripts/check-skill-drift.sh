#!/bin/sh
# Deterministic drift check between the live compiled vandv CLI, skills/vandv/SKILL.md,
# and canonical onboarding .vandv.yaml examples under examples/.
# Runnable locally (make check-skill-drift) and in CI (.github/workflows/ci.yml).
set -eu

SKILL_MAX_BYTES=24000

require_tools() {
  for req_tool in awk grep jq ruby diff mktemp; do
    if ! command -v "$req_tool" >/dev/null 2>&1; then
      echo "check-skill-drift: ${req_tool} is required on PATH" >&2
      exit 1
    fi
  done
}

mk_tmp_dir() {
  mtd_base="${TMPDIR:-/tmp}"
  while [ "$mtd_base" != "/" ] && [ "${mtd_base%/}" != "$mtd_base" ]; do
    mtd_base="${mtd_base%/}"
  done
  mktemp -d "${mtd_base%/}/vandv-drift.XXXXXX"
}

validate_skill_structure() {
  vf_skill="$1"
  ruby -ryaml -e '
    path = ARGV.fetch(0)
    max_bytes = Integer(ARGV.fetch(1))
    raw = File.binread(path)
    if raw.bytesize > max_bytes
      abort("check-skill-drift: SKILL.md exceeds #{max_bytes}-byte limit (#{raw.bytesize} bytes)")
    end
    content = raw.dup.force_encoding(Encoding::UTF_8)
    abort("check-skill-drift: SKILL.md must be valid UTF-8") unless content.valid_encoding?
    lines = content.lines
    abort("check-skill-drift: SKILL.md must start with YAML frontmatter delimiter ---") unless lines[0] && lines[0].strip == "---"
    close_idx = nil
    (1...lines.length).each do |i|
      if lines[i].strip == "---"
        close_idx = i
        break
      end
    end
    abort("check-skill-drift: SKILL.md missing closing YAML frontmatter delimiter ---") if close_idx.nil?
    fm_text = lines[1...close_idx].join
    data = YAML.safe_load(fm_text)
    abort("check-skill-drift: SKILL.md frontmatter must be a YAML mapping") unless data.is_a?(Hash)
    allowed_keys = %w[name description]
    extra_keys = data.keys.map(&:to_s) - allowed_keys
    unless extra_keys.empty?
      abort("check-skill-drift: SKILL.md contains unexpected frontmatter key(s): #{extra_keys.join(", ")}")
    end
    abort("check-skill-drift: SKILL.md frontmatter name must equal \"vandv\"") unless data["name"] == "vandv"
    desc = data["description"]
    abort("check-skill-drift: SKILL.md frontmatter description must be a non-empty string") unless desc.is_a?(String) && !desc.strip.empty?
    body = lines[(close_idx + 1)..-1].join
    abort("check-skill-drift: SKILL.md body after frontmatter must not be empty") if body.strip.empty?
  ' "$vf_skill" "$SKILL_MAX_BYTES"
}

check_retired_and_hygiene_tokens() {
  crt_skill="$1"
  crt_failed=0

  if grep -n -E '(^|[^[:alnum:]_-])--wait([^[:alnum:]_-]|$)' "$crt_skill" >/dev/null 2>&1; then
    echo "check-skill-drift: forbidden retired flag '--wait' found in ${crt_skill}:" >&2
    grep -n -E '(^|[^[:alnum:]_-])--wait([^[:alnum:]_-]|$)' "$crt_skill" >&2
    crt_failed=1
  fi

  if grep -n -i -E '(^|[^[:alnum:]_-])axi[[:space:]]+(run|release)([^[:alnum:]_-]|$)' "$crt_skill" >/dev/null 2>&1; then
    echo "check-skill-drift: forbidden retired 'axi run'/'axi release' reference found in ${crt_skill}:" >&2
    grep -n -i -E '(^|[^[:alnum:]_-])axi[[:space:]]+(run|release)([^[:alnum:]_-]|$)' "$crt_skill" >&2
    crt_failed=1
  fi

  if grep -n -i -E '(^|[^[:alnum:]_-])vandv[[:space:]]+(daemon|update|tui|wizard|axi|help)([^[:alnum:]_-]|$)' "$crt_skill" >/dev/null 2>&1; then
    echo "check-skill-drift: forbidden retired vandv command invocation found in ${crt_skill}:" >&2
    grep -n -i -E '(^|[^[:alnum:]_-])vandv[[:space:]]+(daemon|update|tui|wizard|axi|help)([^[:alnum:]_-]|$)' "$crt_skill" >&2
    crt_failed=1
  fi

  bt="$(printf '\140')"
  crt_bt_re="${bt}(--wait|daemon|axi|axi[[:space:]]+run|axi[[:space:]]+release|update|tui|wizard|help)${bt}"
  if grep -n -i -E "$crt_bt_re" "$crt_skill" >/dev/null 2>&1; then
    echo "check-skill-drift: forbidden backticked retired command/flag token found in ${crt_skill}:" >&2
    grep -n -i -E "$crt_bt_re" "$crt_skill" >&2
    crt_failed=1
  fi

  p_users="Users"
  p_home="home"
  p_root="root"
  crt_home_re="/(${p_users}|${p_home}|${p_root})/"
  if grep -n -E "$crt_home_re" "$crt_skill" >/dev/null 2>&1; then
    echo "check-skill-drift: forbidden hardcoded local home path found in ${crt_skill}:" >&2
    grep -n -E "$crt_home_re" "$crt_skill" >&2
    crt_failed=1
  fi

  return "$crt_failed"
}

extract_skill_invocations() {
  esi_skill="$1"
  awk '
    function is_space(c) {
      return (c == " " || c == "\t" || c == "\r")
    }
    function is_env_assign(tok) {
      return (tok ~ /^[A-Za-z_][A-Za-z0-9_]*=/)
    }
    function is_shell_prefix(tok) {
      return (tok == "$" || tok == "if" || tok == "then" || tok == "elif" || tok == "else" || tok == "do" || tok == "!" || tok == "exec" || tok == "command" || tok == "time")
    }
    function is_vandv_exe(tok) {
      return (tok == "vandv" || tok ~ /\/vandv$/)
    }
    function emit_segment(line_no, seg_len, seg_toks,    idx, subcmd, subsub, start_i, j, t, eqpos, fl, has_help) {
      idx = 1
      while (idx <= seg_len) {
        if (is_shell_prefix(seg_toks[idx]) || is_env_assign(seg_toks[idx])) {
          idx++
        } else if (seg_toks[idx] == "env") {
          idx++
          while (idx <= seg_len) {
            if (seg_toks[idx] == "-u" && idx + 1 <= seg_len) {
              idx += 2
            } else if (seg_toks[idx] ~ /^-/ || is_env_assign(seg_toks[idx])) {
              idx++
            } else {
              break
            }
          }
        } else {
          break
        }
      }
      if (idx > seg_len || !is_vandv_exe(seg_toks[idx])) {
        return
      }
      idx++
      if (idx > seg_len) {
        return
      }
      subcmd = seg_toks[idx]
      subsub = "-"
      start_i = idx + 1
      if ((subcmd == "migrate" || subcmd == "admit") && start_i <= seg_len && substr(seg_toks[start_i], 1, 1) != "-") {
        subsub = seg_toks[start_i]
        start_i++
      }
      has_help = 0
      for (j = start_i; j <= seg_len; j++) {
        if (seg_toks[j] == "--") break
        if (seg_toks[j] == "--help" || seg_toks[j] == "-h") has_help = 1
      }
      if (subcmd == "migrate" && subsub == "-" && !has_help) {
        subsub = "<missing>"
      }
      printf "CMD\t%d\t%s\t%s\n", line_no, subcmd, subsub
      for (j = start_i; j <= seg_len; j++) {
        t = seg_toks[j]
        if (subcmd == "--version" || subcmd == "-V" || subcmd == "--help" || subcmd == "-h") {
          printf "FLAG\t%d\t%s\t%s\t%s\n", line_no, subcmd, subsub, t
          continue
        }
        if (t == "--") {
          break
        }
        if (substr(t, 1, 2) == "--" && length(t) > 2) {
          eqpos = index(t, "=")
          if (eqpos > 3) {
            fl = substr(t, 1, eqpos - 1)
          } else {
            fl = t
          }
          printf "FLAG\t%d\t%s\t%s\t%s\n", line_no, subcmd, subsub, fl
        } else if (substr(t, 1, 1) == "-" && length(t) > 1) {
          printf "FLAG\t%d\t%s\t%s\t%s\n", line_no, subcmd, subsub, t
        }
      }
    }
    function find_dollar_paren_end(text, open_pos, len,    k, ch, depth, sq, dq, es, saved_dq) {
      depth = 1
      sq = 0
      dq = 0
      es = 0
      for (k = open_pos + 1; k <= len; k++) {
        ch = substr(text, k, 1)
        if (sq) {
          if (ch == "\047") sq = 0
        } else if (dq) {
          if (es) {
            es = 0
          } else if (ch == "\\") {
            es = 1
          } else if (ch == "\"") {
            dq = 0
          } else if (ch == "$" && k < len && substr(text, k + 1, 1) == "(") {
            saved_dq[depth] = 1
            depth++
            dq = 0
            k++
          }
        } else {
          if (es) {
            es = 0
          } else if (ch == "\\") {
            es = 1
          } else if (ch == "\047") {
            sq = 1
          } else if (ch == "\"") {
            dq = 1
          } else if (ch == "(") {
            saved_dq[depth] = 0
            depth++
          } else if (ch == ")") {
            depth--
            if (depth == 0) return k
            dq = saved_dq[depth]
          }
        }
      }
      return 0
    }
    function find_backtick_end(text, open_pos, len,    k, ch, es) {
      es = 0
      for (k = open_pos + 1; k <= len; k++) {
        ch = substr(text, k, 1)
        if (es) {
          es = 0
        } else if (ch == "\\") {
          es = 1
        } else if (ch == "\140") {
          return k
        }
      }
      return 0
    }
    function enqueue_subst(inner, line_no) {
      if (inner != "") {
        subst_tail++
        subst_text[subst_tail] = inner
        subst_line[subst_tail] = line_no
      }
    }
    function is_placeholder_char(ch) {
      if (ch == "" || is_space(ch) || ch == "\n") return 0
      if (ch == "<" || ch == ">" || ch == ";" || ch == "&" || ch == "(" || ch == ")") return 0
      if (ch == "\"" || ch == "\047" || ch == "\140" || ch == "$" || ch == "\\") return 0
      return 1
    }
    function find_placeholder_end(text, open_pos, len,    k, ch) {
      if (open_pos + 1 > len) return 0
      for (k = open_pos + 1; k <= len; k++) {
        ch = substr(text, k, 1)
        if (ch == ">") {
          return (k > open_pos + 1) ? k : 0
        }
        if (!is_placeholder_char(ch)) {
          return 0
        }
      }
      return 0
    }
    function consume_redir_target(text, start_pos, len, line_no,    k, ch, end_pos, in_sq, in_dq, esc) {
      k = start_pos
      while (k <= len && is_space(substr(text, k, 1))) {
        k++
      }
      in_sq = 0
      in_dq = 0
      esc = 0
      for (; k <= len; k++) {
        ch = substr(text, k, 1)
        if (in_sq) {
          if (ch == "\047") in_sq = 0
        } else if (in_dq) {
          if (esc) {
            esc = 0
          } else if (ch == "\\") {
            esc = 1
          } else if (ch == "\"") {
            in_dq = 0
          } else if (ch == "$" && k < len && substr(text, k + 1, 1) == "(") {
            end_pos = find_dollar_paren_end(text, k + 1, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, k + 2, end_pos - k - 2), line_no)
              k = end_pos
            }
          } else if (ch == "\140") {
            end_pos = find_backtick_end(text, k, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, k + 1, end_pos - k - 1), line_no)
              k = end_pos
            }
          }
        } else {
          if (esc) {
            esc = 0
          } else if (ch == "\\") {
            esc = 1
          } else if (ch == "\047") {
            in_sq = 1
          } else if (ch == "\"") {
            in_dq = 1
          } else if (ch == "$" && k < len && substr(text, k + 1, 1) == "(") {
            end_pos = find_dollar_paren_end(text, k + 1, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, k + 2, end_pos - k - 2), line_no)
              k = end_pos
            }
          } else if (ch == "\140") {
            end_pos = find_backtick_end(text, k, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, k + 1, end_pos - k - 1), line_no)
              k = end_pos
            }
          } else if (is_space(ch) || ch == ";" || ch == "|" || ch == "&" || ch == "(" || ch == ")" || ch == "<" || ch == ">") {
            return k - 1
          }
        }
      }
      return len
    }
    function scan_shell_text(text, line_no,    len, i, c, nextc, end_pos, in_sq, in_dq, esc, cur, has_tok, seg_len, seg_toks) {
      len = length(text)
      in_sq = 0
      in_dq = 0
      esc = 0
      cur = ""
      has_tok = 0
      seg_len = 0
      for (i = 1; i <= len; i++) {
        c = substr(text, i, 1)
        if (in_sq) {
          if (c == "\047") {
            in_sq = 0
          } else {
            cur = cur c
            has_tok = 1
          }
        } else if (in_dq) {
          if (esc) {
            cur = cur c
            has_tok = 1
            esc = 0
          } else if (c == "\\") {
            esc = 1
          } else if (c == "\"") {
            in_dq = 0
          } else if (c == "$" && i < len && substr(text, i + 1, 1) == "(") {
            end_pos = find_dollar_paren_end(text, i + 1, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, i + 2, end_pos - i - 2), line_no)
              i = end_pos
              has_tok = 1
            } else {
              cur = cur c
              has_tok = 1
            }
          } else if (c == "\140") {
            end_pos = find_backtick_end(text, i, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, i + 1, end_pos - i - 1), line_no)
              i = end_pos
              has_tok = 1
            } else {
              cur = cur c
              has_tok = 1
            }
          } else {
            cur = cur c
            has_tok = 1
          }
        } else {
          if (esc) {
            cur = cur c
            has_tok = 1
            esc = 0
          } else if (c == "\\") {
            esc = 1
          } else if (c == "\047") {
            in_sq = 1
            has_tok = 1
          } else if (c == "\"") {
            in_dq = 1
            has_tok = 1
          } else if (c == "$" && i < len && substr(text, i + 1, 1) == "(") {
            end_pos = find_dollar_paren_end(text, i + 1, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, i + 2, end_pos - i - 2), line_no)
              i = end_pos
              has_tok = 1
            } else {
              cur = cur c
              has_tok = 1
            }
          } else if (c == "\140") {
            end_pos = find_backtick_end(text, i, len)
            if (end_pos > 0) {
              enqueue_subst(substr(text, i + 1, end_pos - i - 1), line_no)
              i = end_pos
              has_tok = 1
            } else {
              cur = cur c
              has_tok = 1
            }
          } else if (c == "#" && !has_tok) {
            break
          } else if (is_space(c)) {
            if (has_tok) {
              seg_len++
              seg_toks[seg_len] = cur
              cur = ""
              has_tok = 0
            }
          } else if (c == ";" || c == "|" || c == "&" || c == "(" || c == ")") {
            if (has_tok) {
              seg_len++
              seg_toks[seg_len] = cur
              cur = ""
              has_tok = 0
            }
            if (seg_len > 0) {
              emit_segment(line_no, seg_len, seg_toks)
              seg_len = 0
            }
            nextc = (i < len ? substr(text, i + 1, 1) : "")
            if ((c == "|" && nextc == "|") || (c == "&" && nextc == "&")) {
              i++
            }
          } else if (c == "<" || c == ">") {
            nextc = (i < len ? substr(text, i + 1, 1) : "")
            if (nextc == "(") {
              end_pos = find_dollar_paren_end(text, i + 1, len)
              if (end_pos > 0) {
                enqueue_subst(substr(text, i + 2, end_pos - i - 2), line_no)
                i = end_pos
                has_tok = 1
              } else {
                cur = cur c
                has_tok = 1
              }
            } else if (c == "<" && (end_pos = find_placeholder_end(text, i, len)) > 0) {
              cur = cur substr(text, i, end_pos - i + 1)
              has_tok = 1
              i = end_pos
            } else {
              if (has_tok) {
                if (cur !~ /^[0-9]+$/) {
                  seg_len++
                  seg_toks[seg_len] = cur
                }
                cur = ""
                has_tok = 0
              }
              if (c == ">" && (nextc == ">" || nextc == "&" || nextc == "|")) {
                i++
              } else if (c == "<" && (nextc == "&" || nextc == ">")) {
                i++
              } else if (c == "<" && nextc == "<") {
                i++
                if (i < len && (substr(text, i + 1, 1) == "-" || substr(text, i + 1, 1) == "<")) {
                  i++
                }
              }
              i = consume_redir_target(text, i + 1, len, line_no)
            }
          } else {
            cur = cur c
            has_tok = 1
          }
        }
      }
      if (has_tok) {
        seg_len++
        seg_toks[seg_len] = cur
      }
      if (seg_len > 0) {
        emit_segment(line_no, seg_len, seg_toks)
      }
    }
    function process_shell_line(text, line_no,    cur_txt, cur_ln) {
      subst_head = 0
      subst_tail = 0
      enqueue_subst(text, line_no)
      while (subst_head < subst_tail) {
        subst_head++
        cur_txt = subst_text[subst_head]
        cur_ln = subst_line[subst_head]
        delete subst_text[subst_head]
        delete subst_line[subst_head]
        scan_shell_text(cur_txt, cur_ln)
      }
    }
    function scan_inline_backticks(line, line_no,    rest, p1, bt_len, delim, srch, offset, p2, idx, run, before_ok, after_ok, span, n_st, st_toks, si, st, eqpos, fl) {
      rest = line
      while ((p1 = index(rest, "`")) > 0) {
        bt_len = 0
        while (substr(rest, p1 + bt_len, 1) == "`") {
          bt_len++
        }
        delim = substr(rest, p1, bt_len)
        rest = substr(rest, p1 + bt_len)
        srch = rest
        offset = 0
        p2 = 0
        while ((idx = index(srch, delim)) > 0) {
          before_ok = (idx == 1 || substr(srch, idx - 1, 1) != "`")
          after_ok = (substr(srch, idx + bt_len, 1) != "`")
          if (before_ok && after_ok) {
            p2 = offset + idx
            break
          }
          run = bt_len
          while (substr(srch, idx + run, 1) == "`") {
            run++
          }
          offset += idx + run - 1
          srch = substr(srch, idx + run)
        }
        if (p2 == 0) continue
        span = substr(rest, 1, p2 - 1)
        rest = substr(rest, p2 + bt_len)
        if (span ~ /(^|[[:space:];|&(\/])vandv[[:space:]]+/) {
          process_shell_line(span, line_no)
        } else {
          n_st = split(span, st_toks, /[[:space:]]+/)
          for (si = 1; si <= n_st; si++) {
            st = st_toks[si]
            if (st == "--") break
            if (substr(st, 1, 2) == "--" && length(st) > 2) {
              eqpos = index(st, "=")
              if (eqpos > 3) {
                fl = substr(st, 1, eqpos - 1)
              } else {
                fl = st
              }
              printf "STANDALONE_FLAG\t%d\t%s\n", line_no, fl
            }
          }
        }
      }
    }
    BEGIN {
      in_fm = 0
      in_fence = 0
      fence_char = ""
      fence_len = 0
      fence_shell = 0
      cont_buf = ""
      cont_line = 0
    }
    {
      if (NR == 1 && $0 ~ /^---[[:space:]]*$/) {
        in_fm = 1
        next
      }
      if (in_fm) {
        if ($0 ~ /^---[[:space:]]*$/) {
          in_fm = 0
        }
        next
      }
      if (!in_fence) {
        if ($0 ~ /^[[:space:]]?[[:space:]]?[[:space:]]?(```+|~~~+)/) {
          f_line = $0
          sub(/^[[:space:]]?[[:space:]]?[[:space:]]?/, "", f_line)
          f_ch = substr(f_line, 1, 1)
          f_len = 0
          while (substr(f_line, f_len + 1, 1) == f_ch) {
            f_len++
          }
          f_rest = substr(f_line, f_len + 1)
          if (f_ch != "`" || index(f_rest, "`") == 0) {
            in_fence = 1
            fence_char = f_ch
            fence_len = f_len
            lang = f_rest
            sub(/^[[:space:]]+/, "", lang)
            sub(/[[:space:]].*$/, "", lang)
            lang = tolower(lang)
            if (lang == "" || lang == "sh" || lang == "bash" || lang == "shell" || lang == "zsh" || lang == "console") {
              fence_shell = 1
            } else {
              fence_shell = 0
            }
            next
          }
        }
        scan_inline_backticks($0, NR)
        next
      }
      if ($0 ~ /^[[:space:]]?[[:space:]]?[[:space:]]?(```+|~~~+)[[:space:]]*$/) {
        c_line = $0
        sub(/^[[:space:]]?[[:space:]]?[[:space:]]?/, "", c_line)
        c_ch = substr(c_line, 1, 1)
        c_len = 0
        while (substr(c_line, c_len + 1, 1) == c_ch) {
          c_len++
        }
        c_rest = substr(c_line, c_len + 1)
        if (c_ch == fence_char && c_len >= fence_len && c_rest ~ /^[[:space:]]*$/) {
          if (cont_buf != "") {
            process_shell_line(cont_buf, cont_line)
            cont_buf = ""
            cont_line = 0
          }
          in_fence = 0
          fence_char = ""
          fence_len = 0
          fence_shell = 0
          next
        }
      }
      if (fence_shell) {
        raw = $0
        if (cont_buf == "") {
          cont_line = NR
        }
        if (raw ~ /\\[[:space:]]*$/) {
          sub(/\\[[:space:]]*$/, " ", raw)
          cont_buf = cont_buf raw
        } else {
          cont_buf = cont_buf raw
          process_shell_line(cont_buf, cont_line)
          cont_buf = ""
          cont_line = 0
        }
      }
    }
    END {
      if (cont_buf != "") {
        process_shell_line(cont_buf, cont_line)
      }
    }
  ' "$esi_skill"
}

probe_flag_live() {
  pfl_bin="$1"
  pfl_home="$2"
  pfl_sub="$3"
  pfl_subsub="$4"
  pfl_flag="$5"

  case "$pfl_flag" in
    *__vandv_probe_*)
      return 1
      ;;
  esac

  if [ "$pfl_sub" = "admit" ] && [ "$pfl_subsub" = "status" ]; then
    VANDV_HOME="$pfl_home" "$pfl_bin" admit status "$pfl_flag" >/dev/null 2>&1
    return $?
  fi

  if [ "$pfl_flag" = "--help" ] || [ "$pfl_flag" = "-h" ]; then
    if [ "$pfl_subsub" = "-" ]; then
      VANDV_HOME="$pfl_home" "$pfl_bin" "$pfl_sub" "$pfl_flag" >/dev/null 2>&1
      return $?
    else
      VANDV_HOME="$pfl_home" "$pfl_bin" "$pfl_sub" "$pfl_subsub" "$pfl_flag" >/dev/null 2>&1
      return $?
    fi
  fi

  if [ "$pfl_sub" = "admit" ] && [ "$pfl_subsub" = "-" ] && [ "$pfl_flag" = "--json" ]; then
    return 1
  fi

  pfl_rc=0
  if [ "$pfl_subsub" = "-" ]; then
    pfl_out="$(VANDV_HOME="$pfl_home" "$pfl_bin" "$pfl_sub" "$pfl_flag" --__vandv_probe_1__ --__vandv_probe_2__ 2>&1)" || pfl_rc=$?
  else
    pfl_out="$(VANDV_HOME="$pfl_home" "$pfl_bin" "$pfl_sub" "$pfl_subsub" "$pfl_flag" --__vandv_probe_1__ --__vandv_probe_2__ 2>&1)" || pfl_rc=$?
  fi

  if [ "$pfl_rc" -eq 0 ]; then
    echo "check-skill-drift: probe unexpectedly exited 0 for ${pfl_sub} ${pfl_subsub} ${pfl_flag}" >&2
    return 1
  fi
  pfl_first="$(printf '%s\n' "$pfl_out" | head -n 1)"
  case "$pfl_first" in
    *__vandv_probe_1__*|*__vandv_probe_2__*)
      return 0
      ;;
    *)
      return 1
      ;;
  esac
}

validate_examples_dir_allowlist() {
  ved_dir="$1"
  if [ -L "$ved_dir" ] || [ ! -d "$ved_dir" ]; then
    echo "check-skill-drift: examples directory missing, symlinked, or non-directory: ${ved_dir}" >&2
    return 1
  fi
  ved_failed=0
  for ved_entry in "$ved_dir"/* "$ved_dir"/.*; do
    ved_base="$(basename -- "$ved_entry")"
    case "$ved_base" in
      .|..|'*'|'.*')
        [ -e "$ved_entry" ] || [ -L "$ved_entry" ] || continue
        case "$ved_base" in
          .|..) continue ;;
        esac
        ;;
    esac
    if [ ! -e "$ved_entry" ] && [ ! -L "$ved_entry" ]; then
      continue
    fi
    if [ -L "$ved_entry" ]; then
      echo "check-skill-drift: refusing symlink in examples/: ${ved_entry}" >&2
      ved_failed=1
      continue
    fi
    case "$ved_base" in
      vandv-lean-proved.yaml|vandv-test-backed.yaml)
        if [ ! -f "$ved_entry" ]; then
          echo "check-skill-drift: non-regular allowlisted example file: ${ved_entry}" >&2
          ved_failed=1
        fi
        ;;
      *)
        echo "check-skill-drift: unexpected file outside examples/ allowlist: ${ved_base}" >&2
        ved_failed=1
        ;;
    esac
  done
  return "$ved_failed"
}

validate_example_config() {
  vec_bin="$1"
  vec_home="$2"
  vec_file="$3"
  vec_expected_policy="$4"
  vec_tmp="$5"

  if [ -L "$vec_file" ]; then
    echo "check-skill-drift: refusing symlink example config: ${vec_file}" >&2
    return 1
  fi
  if [ ! -f "$vec_file" ]; then
    echo "check-skill-drift: missing or non-regular example config: ${vec_file}" >&2
    return 1
  fi

  if ! ruby -ryaml -e '
    path = ARGV.fetch(0)
    expected = ARGV.fetch(1)
    data = YAML.safe_load(File.read(path, encoding: "UTF-8"))
    abort("check-skill-drift: example YAML must be a mapping: #{path}") unless data.is_a?(Hash)
    pol = data.dig("verify", "tests_as_evidence", "policy")
    abort("check-skill-drift: #{path} expected verify.tests_as_evidence.policy=#{expected}, got #{pol.inspect}") unless pol == expected
  ' "$vec_file" "$vec_expected_policy"; then
    return 1
  fi

  vec_json="${vec_tmp}/migrate_config.json"
  if ! VANDV_HOME="$vec_home" "$vec_bin" migrate config --from "$vec_file" --json >"$vec_json"; then
    echo "check-skill-drift: vandv migrate config rejected example: ${vec_file}" >&2
    return 1
  fi

  if ! jq -e '
    .ok == true and
    .command == "migrate config" and
    (.policy_digest | type == "string" and length > 0) and
    (.renames | length == 0) and
    (.retired | length == 0) and
    (.notes | length == 0)
  ' "$vec_json" >/dev/null; then
    echo "check-skill-drift: example ${vec_file} is not clean/zero-warning canonical config:" >&2
    cat "$vec_json" >&2
    return 1
  fi

  vec_canon="${vec_tmp}/canonical.yaml"
  if ! jq -j '.canonical_yaml' "$vec_json" >"$vec_canon"; then
    echo "check-skill-drift: failed to extract canonical_yaml for ${vec_file}" >&2
    return 1
  fi
  if ! diff -u "$vec_file" "$vec_canon" >&2; then
    echo "check-skill-drift: example ${vec_file} differs from canonical VandVCore YAML output" >&2
    return 1
  fi

  vec_roundtrip_dir="${vec_tmp}/roundtrip-$(basename -- "$vec_file")"
  rm -rf -- "$vec_roundtrip_dir" || return 1
  mkdir -p "$vec_roundtrip_dir" || return 1
  cp -- "$vec_file" "${vec_roundtrip_dir}/.vandv.yaml" || return 1
  vec_rt_json="${vec_tmp}/roundtrip.json"
  if ! VANDV_HOME="$vec_home" "$vec_bin" migrate config --from "$vec_roundtrip_dir" --json >"$vec_rt_json"; then
    echo "check-skill-drift: round-trip .vandv.yaml validation failed for ${vec_file}" >&2
    return 1
  fi
  if ! jq -e '
    .ok == true and
    .source_was_canonical == true and
    .already_canonical == true and
    (.renames | length == 0) and
    (.retired | length == 0) and
    (.notes | length == 0)
  ' "$vec_rt_json" >/dev/null; then
    echo "check-skill-drift: round-trip .vandv.yaml not canonical for ${vec_file}:" >&2
    cat "$vec_rt_json" >&2
    return 1
  fi
}

run_drift_check() {
  rdc_root="$1"
  rdc_bin="$2"
  rdc_skill="$3"
  rdc_lean_ex="$4"
  rdc_test_ex="$5"

  require_tools

  if [ -L "$rdc_bin" ] || [ ! -f "$rdc_bin" ] || [ ! -x "$rdc_bin" ]; then
    echo "check-skill-drift: compiled vandv binary missing, symlinked, or non-executable: ${rdc_bin}" >&2
    return 1
  fi
  if [ -L "$rdc_skill" ] || [ ! -f "$rdc_skill" ]; then
    echo "check-skill-drift: SKILL.md missing, symlinked, or non-regular: ${rdc_skill}" >&2
    return 1
  fi
  if [ -e "${rdc_root}/plugin.json" ] || [ -L "${rdc_root}/plugin.json" ]; then
    echo "check-skill-drift: forbidden root plugin.json present in standalone CLI repository" >&2
    return 1
  fi

  validate_skill_structure "$rdc_skill"
  check_retired_and_hygiene_tokens "$rdc_skill"

  rdc_tmp="$(mk_tmp_dir)"
  rdc_cleanup() {
    rm -rf -- "$rdc_tmp"
  }
  trap rdc_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  rdc_home="${rdc_tmp}/absent-vandv-home"

  VANDV_HOME="$rdc_home" "$rdc_bin" --version >/dev/null
  VANDV_HOME="$rdc_home" "$rdc_bin" --help >"${rdc_tmp}/help.txt"
  VANDV_HOME="$rdc_home" "$rdc_bin" capabilities --json >"${rdc_tmp}/caps.json"

  jq -e '.tool == "vandv" and .no_daemon == true and (.commands | length > 0)' "${rdc_tmp}/caps.json" >/dev/null
  jq -r '.commands[]' "${rdc_tmp}/caps.json" | sort -u >"${rdc_tmp}/live_cmds.txt"

  while IFS= read -r live_cmd; do
    [ -n "$live_cmd" ] || continue
    if ! grep -Eq "^[[:space:]]+vandv[[:space:]]+${live_cmd}([[:space:]]|\$)" "${rdc_tmp}/help.txt"; then
      echo "check-skill-drift: live capability command '${live_cmd}' missing from 'vandv --help'" >&2
      return 1
    fi
  done <"${rdc_tmp}/live_cmds.txt"

  awk '
    {
      line = $0
      while (match(line, /--[A-Za-z0-9][A-Za-z0-9-]*/)) {
        print substr(line, RSTART, RLENGTH)
        line = substr(line, RSTART + RLENGTH)
      }
    }
  ' "${rdc_tmp}/help.txt" | sort -u >"${rdc_tmp}/help_flags.txt"

  extract_skill_invocations "$rdc_skill" >"${rdc_tmp}/extracted.tsv"
  if [ ! -s "${rdc_tmp}/extracted.tsv" ]; then
    echo "check-skill-drift: no vandv invocations extracted from ${rdc_skill}" >&2
    return 1
  fi

  awk -F '\t' '$1 == "CMD" { print $3 "\t" $4 }' "${rdc_tmp}/extracted.tsv" | sort -u >"${rdc_tmp}/seen_cmds.tsv"
  awk -F '\t' '$1 == "FLAG" { print $3 "\t" $4 "\t" $5 }' "${rdc_tmp}/extracted.tsv" | sort -u >"${rdc_tmp}/seen_flags.tsv"
  awk -F '\t' '$1 == "STANDALONE_FLAG" { print $3 }' "${rdc_tmp}/extracted.tsv" | sort -u >"${rdc_tmp}/seen_standalone.txt"

  : >"${rdc_tmp}/accepted_flags.txt"
  rdc_failed=0

  while IFS='	' read -r cmd_name sub_name; do
    [ -n "$cmd_name" ] || continue
    case "$cmd_name" in
      --version|-V|--help|-h)
        if ! VANDV_HOME="$rdc_home" "$rdc_bin" "$cmd_name" >/dev/null 2>&1; then
          echo "check-skill-drift: top-level invocation 'vandv ${cmd_name}' rejected by live binary" >&2
          rdc_failed=1
        fi
        ;;
      *)
        if ! grep -Fxq -- "$cmd_name" "${rdc_tmp}/live_cmds.txt"; then
          echo "check-skill-drift: unknown or retired subcommand 'vandv ${cmd_name}' in ${rdc_skill}" >&2
          rdc_failed=1
          continue
        fi
        if [ "$cmd_name" = "migrate" ]; then
          case "$sub_name" in
            db|config|-)
              ;;
            *)
              echo "check-skill-drift: unknown migrate subcommand 'vandv migrate ${sub_name}' in ${rdc_skill}" >&2
              rdc_failed=1
              ;;
          esac
        elif [ "$cmd_name" = "admit" ] && [ "$sub_name" != "-" ]; then
          if [ "$sub_name" != "status" ]; then
            echo "check-skill-drift: unknown admit subcommand 'vandv admit ${sub_name}' in ${rdc_skill}" >&2
            rdc_failed=1
          fi
        fi
        ;;
    esac
  done <"${rdc_tmp}/seen_cmds.tsv"

  while IFS='	' read -r rec_kind rec_line rec_cmd _rec_sub rec_flag; do
    [ "$rec_kind" = "FLAG" ] || continue
    case "$rec_cmd" in
      respond|sync|abort|eject-change|gate-escape)
        if [ "$rec_flag" = "--human-only" ]; then
          echo "check-skill-drift: forbidden hardcoded '--human-only' on 'vandv ${rec_cmd}' example invocation at ${rdc_skill}:${rec_line} (omit --human-only on initialized-repo recipes; adopt persisted ownership)" >&2
          rdc_failed=1
        fi
        ;;
    esac
  done <"${rdc_tmp}/extracted.tsv"

  while IFS='	' read -r f_cmd f_sub f_flag; do
    [ -n "$f_cmd" ] || continue
    case "$f_cmd" in
      --version|-V|--help|-h)
        echo "check-skill-drift: unexpected extra flag '${f_flag}' after top-level 'vandv ${f_cmd}' in ${rdc_skill}" >&2
        rdc_failed=1
        continue
        ;;
    esac
    if ! grep -Fxq -- "$f_cmd" "${rdc_tmp}/live_cmds.txt"; then
      rdc_failed=1
      continue
    fi
    if [ "$f_cmd" = "migrate" ] && [ "$f_sub" = "<missing>" ]; then
      rdc_failed=1
      continue
    fi
    if probe_flag_live "$rdc_bin" "$rdc_home" "$f_cmd" "$f_sub" "$f_flag"; then
      printf '%s\n' "$f_flag" >>"${rdc_tmp}/accepted_flags.txt"
    else
      if [ "$f_sub" = "-" ]; then
        echo "check-skill-drift: unknown or retired flag '${f_flag}' for 'vandv ${f_cmd}' in ${rdc_skill}" >&2
      else
        echo "check-skill-drift: unknown or retired flag '${f_flag}' for 'vandv ${f_cmd} ${f_sub}' in ${rdc_skill}" >&2
      fi
      rdc_failed=1
    fi
  done <"${rdc_tmp}/seen_flags.tsv"

  while IFS= read -r s_flag; do
    [ -n "$s_flag" ] || continue
    if grep -Fxq -- "$s_flag" "${rdc_tmp}/help_flags.txt" || grep -Fxq -- "$s_flag" "${rdc_tmp}/accepted_flags.txt"; then
      continue
    fi
    s_found=0
    while IFS= read -r cand_cmd; do
      [ -n "$cand_cmd" ] || continue
      if [ "$cand_cmd" = "migrate" ]; then
        if probe_flag_live "$rdc_bin" "$rdc_home" "migrate" "db" "$s_flag" || \
           probe_flag_live "$rdc_bin" "$rdc_home" "migrate" "config" "$s_flag"; then
          s_found=1
          break
        fi
      else
        if probe_flag_live "$rdc_bin" "$rdc_home" "$cand_cmd" "-" "$s_flag"; then
          s_found=1
          break
        fi
      fi
    done <"${rdc_tmp}/live_cmds.txt"
    if [ "$s_found" -eq 0 ]; then
      echo "check-skill-drift: standalone flag '${s_flag}' in ${rdc_skill} is not accepted by any live vandv subcommand" >&2
      rdc_failed=1
    fi
  done <"${rdc_tmp}/seen_standalone.txt"

  awk -F '\t' '{ print $1 }' "${rdc_tmp}/seen_cmds.tsv" | sort -u >"${rdc_tmp}/seen_top_cmds.txt"
  while IFS= read -r live_cmd; do
    [ -n "$live_cmd" ] || continue
    if ! grep -Fxq -- "$live_cmd" "${rdc_tmp}/seen_top_cmds.txt"; then
      echo "check-skill-drift: live subcommand 'vandv ${live_cmd}' is not documented in ${rdc_skill}" >&2
      rdc_failed=1
    fi
  done <"${rdc_tmp}/live_cmds.txt"

  for req_sub in "migrate	db" "migrate	config" "admit	status"; do
    if ! grep -Fxq -- "$req_sub" "${rdc_tmp}/seen_cmds.tsv"; then
      echo "check-skill-drift: required live subcommand '${req_sub}' is not documented in ${rdc_skill}" >&2
      rdc_failed=1
    fi
  done

  for req_ex_ref in "examples/vandv-lean-proved.yaml" "examples/vandv-test-backed.yaml"; do
    if ! grep -Fq -- "$req_ex_ref" "$rdc_skill"; then
      echo "check-skill-drift: required onboarding example reference '${req_ex_ref}' missing from ${rdc_skill}" >&2
      rdc_failed=1
    fi
  done

  if ! validate_examples_dir_allowlist "${rdc_root}/examples"; then
    rdc_failed=1
  fi
  if ! validate_example_config "$rdc_bin" "$rdc_home" "$rdc_lean_ex" "forbid" "$rdc_tmp"; then
    rdc_failed=1
  fi
  if ! validate_example_config "$rdc_bin" "$rdc_home" "$rdc_test_ex" "allow" "$rdc_tmp"; then
    rdc_failed=1
  fi

  if [ -e "$rdc_home" ] || [ -L "$rdc_home" ]; then
    echo "check-skill-drift: cold-RO probe unexpectedly created VANDV_HOME: ${rdc_home}" >&2
    rdc_failed=1
  fi

  rm -rf -- "$rdc_tmp"
  trap - EXIT INT TERM

  if [ "$rdc_failed" -ne 0 ]; then
    return 1
  fi

  return 0
}

run_self_tests() {
  require_tools
  self_script="$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")"
  repo_root="$(git rev-parse --show-toplevel)"
  live_bin="${VANDV_BIN:-${repo_root}/.lake/build/bin/vandv}"
  if [ -L "$live_bin" ] || [ ! -f "$live_bin" ] || [ ! -x "$live_bin" ]; then
    echo "check-skill-drift --self-test: compiled vandv binary required at ${live_bin} (run 'make build')" >&2
    exit 1
  fi

  st_root="$(mk_tmp_dir)"
  batch_pids=""
  st_cleanup() {
    for bp in $batch_pids; do
      kill "$bp" 2>/dev/null || true
    done
    for bp in $batch_pids; do
      wait "$bp" 2>/dev/null || true
    done
    rm -rf -- "$st_root"
  }
  trap st_cleanup EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  make_fixture_dir() {
    mfd_dir="$1"
    mkdir -p "${mfd_dir}/skills/vandv" "${mfd_dir}/examples"
    cp -- "${repo_root}/skills/vandv/SKILL.md" "${mfd_dir}/skills/vandv/SKILL.md"
    cp -- "${repo_root}/examples/vandv-lean-proved.yaml" "${mfd_dir}/examples/vandv-lean-proved.yaml"
    cp -- "${repo_root}/examples/vandv-test-backed.yaml" "${mfd_dir}/examples/vandv-test-backed.yaml"
  }

  expect_fail_case() {
    efc_label="$1"
    efc_dir="$2"
    efc_expect="$3"
    efc_key="$(printf '%s' "$efc_label" | tr '/ ' '__')"
    efc_log="${st_root}/probe-${efc_key}.log"
    efc_rc=0
    VANDV_BIN="$live_bin" \
    VANDV_DRIFT_ROOT="$efc_dir" \
      "$self_script" >"$efc_log" 2>&1 || efc_rc=$?
    if [ "$efc_rc" -eq 0 ]; then
      echo "check-skill-drift --self-test FAILED (${efc_label}): expected non-zero exit" >&2
      exit 1
    fi
    if [ -n "$efc_expect" ] && ! grep -Fq -- "$efc_expect" "$efc_log"; then
      echo "check-skill-drift --self-test FAILED (${efc_label}): expected '${efc_expect}', got:" >&2
      cat "$efc_log" >&2
      exit 1
    fi
  }

  # Positive baseline
  st_pos="${st_root}/case-positive"
  make_fixture_dir "$st_pos"
  if ! VANDV_BIN="$live_bin" VANDV_DRIFT_ROOT="$st_pos" "$self_script" >/dev/null 2>&1; then
    echo "check-skill-drift --self-test FAILED (positive): clean baseline failed" >&2
    VANDV_BIN="$live_bin" VANDV_DRIFT_ROOT="$st_pos" "$self_script" || true
    exit 1
  fi

  # Unknown CLI arg to script itself
  st_arg_rc=0
  "$self_script" --unknown-arg >/dev/null 2>&1 || st_arg_rc=$?
  if [ "$st_arg_rc" -ne 2 ]; then
    echo "check-skill-drift --self-test FAILED (unknown-arg): expected exit 2, got ${st_arg_rc}" >&2
    exit 1
  fi

  bt="$(printf '\140')"
  fence="${bt}${bt}${bt}"
  dlr="$(printf '\044')"
  fence4="${fence}${bt}"

  run_st_batch_1() {
  # Negative 1: unknown subcommand
  st_case="${st_root}/case-unknown-subcmd"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv frobnicate --json\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "unknown-subcommand" "$st_case" "unknown or retired subcommand 'vandv frobnicate'"

  # Negative 2: unknown flag on valid subcommand
  st_case="${st_root}/case-unknown-flag"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv run --nonexistent-flag --intent "Validate drift detection"\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "unknown-flag" "$st_case" "unknown or retired flag '--nonexistent-flag' for 'vandv run'"

  # Negative 3: standalone unknown backticked flag
  st_case="${st_root}/case-standalone-unknown-flag"
  make_fixture_dir "$st_case"
  printf '\nDo not pass %s--bogus-standalone-flag%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "standalone-unknown-flag" "$st_case" "standalone flag '--bogus-standalone-flag'"

  # Negative 4: retired --wait invocation
  st_case="${st_root}/case-retired-wait"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv run --wait --intent "Validate retired flag check"\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "retired-wait" "$st_case" "forbidden retired flag '--wait'"

  # Negative 5: retired daemon invocation
  st_case="${st_root}/case-retired-daemon"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv daemon start\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "retired-daemon" "$st_case" "forbidden retired vandv command invocation"

  # Negative 6: retired axi run / axi release
  st_case="${st_root}/case-retired-axi-run"
  make_fixture_dir "$st_case"
  printf '\nRun %svandv axi run%s to start.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "retired-axi-run" "$st_case" "forbidden retired 'axi run'/'axi release'"

  st_case="${st_root}/case-retired-axi-release"
  make_fixture_dir "$st_case"
  printf '\nUse %saxi release%s when done.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "retired-axi-release" "$st_case" "forbidden retired 'axi run'/'axi release'"

  # Negative 7: retired update / tui / wizard
  for retired_cmd in update tui wizard; do
    st_case="${st_root}/case-retired-${retired_cmd}"
    make_fixture_dir "$st_case"
    printf '\n%ssh\nvandv %s\n%s\n' "$fence" "$retired_cmd" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
    expect_fail_case "retired-${retired_cmd}" "$st_case" "forbidden retired vandv command invocation"
  done

  # Negative 8: missing live subcommand coverage (remove gc section)
  st_case="${st_root}/case-missing-coverage"
  make_fixture_dir "$st_case"
  grep -v 'vandv gc' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "missing-coverage" "$st_case" "live subcommand 'vandv gc' is not documented"

  # Negative 9: invalid frontmatter name, unexpected frontmatter key, empty description
  st_case="${st_root}/case-bad-frontmatter"
  make_fixture_dir "$st_case"
  sed 's/^name: vandv$/name: wrong-name/' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "bad-frontmatter" "$st_case" 'frontmatter name must equal "vandv"'

  st_case="${st_root}/case-extra-frontmatter-key"
  make_fixture_dir "$st_case"
  awk 'NR == 2 { print "extra_key: forbidden" } { print }' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "extra-frontmatter-key" "$st_case" "unexpected frontmatter key"

  st_case="${st_root}/case-empty-description"
  make_fixture_dir "$st_case"
  ruby -e '
    p = ARGV.fetch(0)
    txt = File.read(p, encoding: "UTF-8")
    txt.sub!(/\A---\n.*?---\n/m, "---\nname: vandv\ndescription: \"   \"\n---\n")
    File.write(p, txt)
  ' "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "empty-description" "$st_case" "frontmatter description must be a non-empty string"

  # Negative 10: SKILL.md exceeds 24,000-byte UTF-8 cap
  st_case="${st_root}/case-oversize-skill"
  make_fixture_dir "$st_case"
  ruby -e '
    p = ARGV.fetch(0)
    cur = File.size(p)
    pad = (24001 - cur)
    File.open(p, "ab") { |f| f.write("a" * pad) } if pad > 0
  ' "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "oversize-skill" "$st_case" "exceeds 24000-byte limit"

  # Negative 11: hardcoded local home path in SKILL.md
  st_p_users="Users"
  st_case="${st_root}/case-home-path-skill"
  make_fixture_dir "$st_case"
  printf '\nExample path: /%s/alice/work\n' "$st_p_users" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "home-path-skill" "$st_case" "forbidden hardcoded local home path"

  # Negative 12: symlink SKILL.md refused
  st_case="${st_root}/case-symlink-skill"
  make_fixture_dir "$st_case"
  mv "${st_case}/skills/vandv/SKILL.md" "${st_case}/real-skill.md"
  ln -s "${st_case}/real-skill.md" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "symlink-skill" "$st_case" "SKILL.md missing, symlinked, or non-regular"

  }

  run_st_batch_2() {
  # Negative 13: admit --json without status and admit status --memory refused
  st_case="${st_root}/case-admit-json-without-status"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv admit --json -- true\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "admit-json-without-status" "$st_case" "unknown or retired flag '--json' for 'vandv admit'"

  st_case="${st_root}/case-admit-status-memory"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv admit status --memory 1GiB\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "admit-status-memory" "$st_case" "unknown or retired flag '--memory' for 'vandv admit status'"

  # Negative 14: bare vandv migrate without db/config and if-prefixed unknown flag
  st_case="${st_root}/case-bare-migrate"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv migrate --json\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "bare-migrate" "$st_case" "unknown migrate subcommand 'vandv migrate <missing>'"

  st_case="${st_root}/case-if-prefixed-flag"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nif vandv status --bogus-if-flag; then echo ok; fi\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "if-prefixed-flag" "$st_case" "unknown or retired flag '--bogus-if-flag' for 'vandv status'"

  # Negative 15: forbidden root plugin.json
  st_case="${st_root}/case-root-plugin-json"
  make_fixture_dir "$st_case"
  printf '{"name":"vandv"}\n' > "${st_case}/plugin.json"
  expect_fail_case "root-plugin-json" "$st_case" "forbidden root plugin.json"

  # Negative 16: unexpected file in examples/ allowlist
  st_case="${st_root}/case-unexpected-example"
  make_fixture_dir "$st_case"
  printf 'allow_repo_commands: false\n' > "${st_case}/examples/extra.yaml"
  expect_fail_case "unexpected-example" "$st_case" "unexpected file outside examples/ allowlist: extra.yaml"

  # Negative 17: legacy non-canonical example config (commands.test rename)
  st_case="${st_root}/case-legacy-example"
  make_fixture_dir "$st_case"
  sed 's/^  verify: make test$/  test: make test/' "${st_case}/examples/vandv-test-backed.yaml" > "${st_case}/ex.tmp"
  mv "${st_case}/ex.tmp" "${st_case}/examples/vandv-test-backed.yaml"
  expect_fail_case "legacy-example" "$st_case" "is not clean/zero-warning canonical config"

  # Negative 18: example config with allow_repo_commands omitted (note warning)
  st_case="${st_root}/case-warning-example"
  make_fixture_dir "$st_case"
  grep -v '^allow_repo_commands:' "${st_case}/examples/vandv-lean-proved.yaml" > "${st_case}/ex.tmp"
  mv "${st_case}/ex.tmp" "${st_case}/examples/vandv-lean-proved.yaml"
  expect_fail_case "warning-example" "$st_case" "is not clean/zero-warning canonical config"

  # Negative 19: unsupported single-dash flags in shell fences and inline backticks
  st_case="${st_root}/case-short-flag-fence"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv run -z --intent "probe"\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "short-flag-fence" "$st_case" "unknown or retired flag '-z' for 'vandv run'"

  st_case="${st_root}/case-short-flag-inline"
  make_fixture_dir "$st_case"
  printf '\nInspect via %svandv status -x%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "short-flag-inline" "$st_case" "unknown or retired flag '-x' for 'vandv status'"

  # Negative 20: double-quoted $(...), nested $(...), and backtick command substitutions
  st_case="${st_root}/case-dq-cmd-subst"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nout="%s(vandv bogus-subst --json)"\n%s\n' "$fence" "$dlr" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "dq-cmd-subst" "$st_case" "unknown or retired subcommand 'vandv bogus-subst'"

  st_case="${st_root}/case-nested-cmd-subst"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nout="%s(echo "%s(vandv nested-subst --json)")"\n%s\n' "$fence" "$dlr" "$dlr" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "nested-cmd-subst" "$st_case" "unknown or retired subcommand 'vandv nested-subst'"

  st_case="${st_root}/case-dq-backtick-subst"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nout="%svandv bogus-bt --json%s"\n%s\n' "$fence" "$bt" "$bt" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "dq-backtick-subst" "$st_case" "unknown or retired subcommand 'vandv bogus-bt'"

  # Negative 21: inline backtick chains (&&, env prefix)
  st_case="${st_root}/case-inline-and-chain"
  make_fixture_dir "$st_case"
  printf '\nRun %scd repo && vandv frobnicate%s to test.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "inline-and-chain" "$st_case" "unknown or retired subcommand 'vandv frobnicate'"

  st_case="${st_root}/case-inline-env-prefix"
  make_fixture_dir "$st_case"
  printf '\nRun %senv VANDV_HOME=/tmp/x vandv frobnicate%s to test.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "inline-env-prefix" "$st_case" "unknown or retired subcommand 'vandv frobnicate'"

  # Negative 22: extra flags or arguments after top-level --version / --help emit explicit diagnostics
  st_case="${st_root}/case-top-level-extra-flag"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv --version --bogus-ver\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "top-level-extra-flag" "$st_case" "unexpected extra flag '--bogus-ver' after top-level 'vandv --version'"

  st_case="${st_root}/case-top-level-extra-pos"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv --help extra-positional\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "top-level-extra-pos" "$st_case" "unexpected extra flag 'extra-positional' after top-level 'vandv --help'"

  st_case="${st_root}/case-help-subcommand"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv help\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "help-subcommand" "$st_case" "forbidden retired vandv command invocation"

  st_case="${st_root}/case-prose-help"
  make_fixture_dir "$st_case"
  printf '\nRun vandv help for command details.\n' >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "prose-help" "$st_case" "forbidden retired vandv command invocation"

  for ret_bt in daemon update tui wizard axi help; do
    st_case="${st_root}/case-backtick-retired-${ret_bt}"
    make_fixture_dir "$st_case"
    printf '\nDo not invoke %s%s%s directly.\n' "$bt" "$ret_bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
    expect_fail_case "backtick-retired-${ret_bt}" "$st_case" "forbidden backticked retired command/flag token"
  done

  }

  run_st_batch_3() {
  for bad_fl in --dry_run ---bad --foo.bar --=bad -_; do
    st_case="${st_root}/case-bad-flag-${bad_fl}"
    make_fixture_dir "$st_case"
    printf '\n%ssh\nvandv run %s --intent "probe"\n%s\n' "$fence" "$bad_fl" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
    expect_fail_case "bad-flag-${bad_fl}" "$st_case" "unknown or retired flag '${bad_fl}' for 'vandv run'"
  done

  st_case="${st_root}/case-standalone-underscore"
  make_fixture_dir "$st_case"
  printf '\nAvoid %s--dry_run%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "standalone-underscore" "$st_case" "standalone flag '--dry_run'"

  st_case="${st_root}/case-standalone-triple-dash"
  make_fixture_dir "$st_case"
  printf '\nAvoid %s---bad%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "standalone-triple-dash" "$st_case" "standalone flag '---bad'"

  st_case="${st_root}/case-standalone-secondary-flag"
  make_fixture_dir "$st_case"
  printf '\nPass %s--intent <text> --bogus-second%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "standalone-secondary-flag" "$st_case" "standalone flag '--bogus-second'"

  st_case="${st_root}/case-standalone-double-bt"
  make_fixture_dir "$st_case"
  printf '\nPass %s%s--bogus-double-bt%s%s.\n' "$bt" "$bt" "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "standalone-double-bt" "$st_case" "standalone flag '--bogus-double-bt'"

  st_case="${st_root}/case-four-backtick-fence"
  make_fixture_dir "$st_case"
  printf '\n%ssh\n%s\nvandv run --bogus-four-bt --intent "probe"\n%s\n' "$fence4" "$fence" "$fence4" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "four-backtick-fence" "$st_case" "unknown or retired flag '--bogus-four-bt' for 'vandv run'"

  st_case="${st_root}/case-backtick-fence-inner-tilde"
  make_fixture_dir "$st_case"
  printf '\n%ssh\n~~~\nvandv run --bogus-after-tilde --intent "probe"\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "backtick-fence-inner-tilde" "$st_case" "unknown or retired flag '--bogus-after-tilde' for 'vandv run'"

  st_case="${st_root}/case-tilde-fence"
  make_fixture_dir "$st_case"
  printf '\n~~~sh\nvandv run --bogus-tilde --intent "probe"\n~~~\n' >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "tilde-fence" "$st_case" "unknown or retired flag '--bogus-tilde' for 'vandv run'"

  st_case="${st_root}/case-indented-tilde-fence"
  make_fixture_dir "$st_case"
  printf '\n   ~~~sh\nvandv run --bogus-indented --intent "probe"\n   ~~~\n' >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "indented-tilde-fence" "$st_case" "unknown or retired flag '--bogus-indented' for 'vandv run'"

  st_case="${st_root}/case-admit-bogus"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv admit bogus\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "admit-bogus" "$st_case" "unknown admit subcommand 'vandv admit bogus'"

  st_case="${st_root}/case-migrate-bogus"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv migrate bogus\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "migrate-bogus" "$st_case" "unknown migrate subcommand 'vandv migrate bogus'"

  st_case="${st_root}/case-missing-migrate-db"
  make_fixture_dir "$st_case"
  grep -v 'vandv migrate db' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "missing-migrate-db" "$st_case" "required live subcommand 'migrate	db' is not documented"

  st_case="${st_root}/case-missing-migrate-config"
  make_fixture_dir "$st_case"
  grep -v 'vandv migrate config' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "missing-migrate-config" "$st_case" "required live subcommand 'migrate	config' is not documented"

  st_case="${st_root}/case-missing-admit-status"
  make_fixture_dir "$st_case"
  sed 's/vandv admit status/vandv status/g' "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
  mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "missing-admit-status" "$st_case" "required live subcommand 'admit	status' is not documented"

  for req_ref in "examples/vandv-lean-proved.yaml" "examples/vandv-test-backed.yaml"; do
    st_case="${st_root}/case-missing-ref-$(basename -- "$req_ref")"
    make_fixture_dir "$st_case"
    grep -Fv "$req_ref" "${st_case}/skills/vandv/SKILL.md" > "${st_case}/skill.tmp"
    mv "${st_case}/skill.tmp" "${st_case}/skills/vandv/SKILL.md"
    expect_fail_case "missing-ref-${req_ref}" "$st_case" "required onboarding example reference '${req_ref}' missing"
  done

  st_case="${st_root}/case-wrong-lean-policy"
  make_fixture_dir "$st_case"
  sed 's/^    policy: forbid$/    policy: allow/' "${st_case}/examples/vandv-lean-proved.yaml" > "${st_case}/ex.tmp"
  mv "${st_case}/ex.tmp" "${st_case}/examples/vandv-lean-proved.yaml"
  expect_fail_case "wrong-lean-policy" "$st_case" "expected verify.tests_as_evidence.policy=forbid"

  st_case="${st_root}/case-wrong-test-policy"
  make_fixture_dir "$st_case"
  sed 's/^    policy: allow$/    policy: forbid/' "${st_case}/examples/vandv-test-backed.yaml" > "${st_case}/ex.tmp"
  mv "${st_case}/ex.tmp" "${st_case}/examples/vandv-test-backed.yaml"
  expect_fail_case "wrong-test-policy" "$st_case" "expected verify.tests_as_evidence.policy=allow"

  st_case="${st_root}/case-reordered-example-yaml"
  make_fixture_dir "$st_case"
  awk '
    /^chronic_churn_threshold:/ { tail = $0; next }
    { lines[++n] = $0 }
    END {
      print lines[1]
      print tail
      for (i = 2; i <= n; i++) print lines[i]
    }
  ' "${st_case}/examples/vandv-lean-proved.yaml" > "${st_case}/ex.tmp"
  mv "${st_case}/ex.tmp" "${st_case}/examples/vandv-lean-proved.yaml"
  expect_fail_case "reordered-example-yaml" "$st_case" "differs from canonical VandVCore YAML output"

  }

  run_st_batch_4() {
  st_case="${st_root}/case-symlink-example"
  make_fixture_dir "$st_case"
  mv "${st_case}/examples/vandv-lean-proved.yaml" "${st_case}/real-lean.yaml"
  ln -s "${st_case}/real-lean.yaml" "${st_case}/examples/vandv-lean-proved.yaml"
  expect_fail_case "symlink-example" "$st_case" "refusing symlink in examples/"
  if ! grep -Fq -- "refusing symlink example config" "${st_root}/probe-symlink-example.log"; then
    echo "check-skill-drift --self-test FAILED (symlink-example): expected 'refusing symlink example config'" >&2
    cat "${st_root}/probe-symlink-example.log" >&2
    exit 1
  fi

  st_case="${st_root}/case-cold-ro-violation"
  make_fixture_dir "$st_case"
  dirty_ro_bin="${st_root}/dirty-ro-vandv"
  cat <<EOF > "$dirty_ro_bin"
#!/bin/sh
set -eu
mkdir -m 0700 -p "\${VANDV_HOME}"
exec "${live_bin}" "\$@"
EOF
  chmod 0755 "$dirty_ro_bin"
  st_ro_rc=0
  VANDV_BIN="$dirty_ro_bin" VANDV_DRIFT_ROOT="$st_case" "$self_script" >"${st_root}/probe-cold-ro-violation.log" 2>&1 || st_ro_rc=$?
  if [ "$st_ro_rc" -eq 0 ] || ! grep -Fq -- "cold-RO probe unexpectedly created VANDV_HOME" "${st_root}/probe-cold-ro-violation.log"; then
    echo "check-skill-drift --self-test FAILED (cold-ro-violation): expected cold-RO VANDV_HOME failure" >&2
    cat "${st_root}/probe-cold-ro-violation.log" >&2
    exit 1
  fi

  st_case="${st_root}/case-ignore-ambient-skill-file"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv frobnicate\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  st_sf_rc=0
  VANDV_SKILL_FILE="${repo_root}/skills/vandv/SKILL.md" VANDV_BIN="$live_bin" VANDV_DRIFT_ROOT="$st_case" \
    "$self_script" >"${st_root}/probe-ignore-ambient-skill-file.log" 2>&1 || st_sf_rc=$?
  if [ "$st_sf_rc" -eq 0 ] || ! grep -Fq -- "unknown or retired subcommand 'vandv frobnicate'" "${st_root}/probe-ignore-ambient-skill-file.log"; then
    echo "check-skill-drift --self-test FAILED (ignore-ambient-skill-file): ambient VANDV_SKILL_FILE hijacked drift_root" >&2
    cat "${st_root}/probe-ignore-ambient-skill-file.log" >&2
    exit 1
  fi

  # Negative 23: R2 guard forbids hardcoded --human-only on initialized-repo recipes
  for ho_cmd in respond sync abort eject-change gate-escape; do
    st_case="${st_root}/case-hardcoded-human-only-${ho_cmd}"
    make_fixture_dir "$st_case"
    printf '\n%ssh\nvandv %s --human-only --json\n%s\n' "$fence" "$ho_cmd" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
    expect_fail_case "hardcoded-human-only-${ho_cmd}" "$st_case" "forbidden hardcoded '--human-only' on 'vandv ${ho_cmd}' example invocation"
  done

  st_case="${st_root}/case-inline-hardcoded-human-only-abort"
  make_fixture_dir "$st_case"
  printf '\nCancel via %svandv abort --run run-1 --reason "test" --human-only --json%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "inline-hardcoded-human-only-abort" "$st_case" "forbidden hardcoded '--human-only' on 'vandv abort' example invocation"

  # Negative 24: angle-bracket placeholders (including <b|current>) and shell redirections must not truncate flag scanning
  st_case="${st_root}/case-placeholder-human-only-abort"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv abort --run <id> --reason "test" --human-only --json\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-human-only-abort" "$st_case" "forbidden hardcoded '--human-only' on 'vandv abort' example invocation"

  st_case="${st_root}/case-placeholder-human-only-respond"
  make_fixture_dir "$st_case"
  printf '\nRecover via %svandv respond --run <id> --action retry --human-only --json%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-human-only-respond" "$st_case" "forbidden hardcoded '--human-only' on 'vandv respond' example invocation"

  st_case="${st_root}/case-placeholder-human-only-eject"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv eject-change --change <id> --reason "x" --human-only\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-human-only-eject" "$st_case" "forbidden hardcoded '--human-only' on 'vandv eject-change' example invocation"

  st_case="${st_root}/case-placeholder-pipe-human-only-sync"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv sync --branch <b|current> --human-only\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-pipe-human-only-sync" "$st_case" "forbidden hardcoded '--human-only' on 'vandv sync' example invocation"

  st_case="${st_root}/case-placeholder-human-only-gate-escape"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv gate-escape --defect <id> --commit <sha> --reason "x" --human-only\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-human-only-gate-escape" "$st_case" "forbidden hardcoded '--human-only' on 'vandv gate-escape' example invocation"

  st_case="${st_root}/case-placeholder-unknown-flag-status"
  make_fixture_dir "$st_case"
  printf '\nCheck via %svandv status --run <id> --repo <path> --bogus-after-placeholder --json%s.\n' "$bt" "$bt" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "placeholder-unknown-flag-status" "$st_case" "unknown or retired flag '--bogus-after-placeholder' for 'vandv status'"

  st_case="${st_root}/case-redir-human-only-abort"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv abort --run run-1 >/dev/null 2>&1 --human-only\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "redir-human-only-abort" "$st_case" "forbidden hardcoded '--human-only' on 'vandv abort' example invocation"

  st_case="${st_root}/case-proc-subst-bogus"
  make_fixture_dir "$st_case"
  printf '\n%ssh\nvandv run --intent-file <(vandv frobnicate) --json\n%s\n' "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  expect_fail_case "proc-subst-bogus" "$st_case" "unknown or retired subcommand 'vandv frobnicate'"

  st_case="${st_root}/case-positive-run-human-only-optin"
  make_fixture_dir "$st_case"
  printf '\nOpt in with %s--human-only%s on run:\n\n%ssh\nvandv run --intent "Opt-in human-only init" --owner owner-id --human-only --json\n%s\n' "$bt" "$bt" "$fence" "$fence" >> "${st_case}/skills/vandv/SKILL.md"
  if ! VANDV_BIN="$live_bin" VANDV_DRIFT_ROOT="$st_case" "$self_script" >/dev/null 2>&1; then
    echo "check-skill-drift --self-test FAILED (positive-run-human-only-optin): opt-in vandv run --human-only and standalone prose rejected" >&2
    VANDV_BIN="$live_bin" VANDV_DRIFT_ROOT="$st_case" "$self_script" || true
    exit 1
  fi
  }

  run_st_batch_1 >"${st_root}/batch-1.log" 2>&1 &
  b1_pid=$!
  run_st_batch_2 >"${st_root}/batch-2.log" 2>&1 &
  b2_pid=$!
  run_st_batch_3 >"${st_root}/batch-3.log" 2>&1 &
  b3_pid=$!
  run_st_batch_4 >"${st_root}/batch-4.log" 2>&1 &
  b4_pid=$!
  batch_pids="$b1_pid $b2_pid $b3_pid $b4_pid"

  st_failed=0
  b_idx=1
  for bp in $batch_pids; do
    b_rc=0
    wait "$bp" || b_rc=$?
    if [ "$b_rc" -ne 0 ]; then
      cat "${st_root}/batch-${b_idx}.log" >&2
      st_failed=1
    fi
    b_idx=$((b_idx + 1))
  done
  batch_pids=""

  if [ "$st_failed" -ne 0 ]; then
    exit 1
  fi

  echo "check-skill-drift --self-test: OK"
}

case "$#" in
  0)
    drift_root="${VANDV_DRIFT_ROOT:-$(git rev-parse --show-toplevel)}"
    vandv_bin="${VANDV_BIN:-${drift_root}/.lake/build/bin/vandv}"
    skill_file="${drift_root}/skills/vandv/SKILL.md"
    lean_example="${drift_root}/examples/vandv-lean-proved.yaml"
    test_example="${drift_root}/examples/vandv-test-backed.yaml"
    run_drift_check "$drift_root" "$vandv_bin" "$skill_file" "$lean_example" "$test_example"
    echo "check-skill-drift: OK"
    ;;
  1)
    case "$1" in
      --self-test)
        run_self_tests "$0"
        ;;
      *)
        echo "usage: $0 [--self-test]" >&2
        exit 2
        ;;
    esac
    ;;
  *)
    echo "usage: $0 [--self-test]" >&2
    exit 2
    ;;
esac
