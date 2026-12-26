#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sqlite3.h"

static void die_sql(sqlite3 *db, const char *ctx, int rc) {
  fprintf(stderr, "mk_v1_fixtures: %s failed (rc=%d): %s\n",
          ctx, rc, db ? sqlite3_errmsg(db) : "no db");
  if (db) {
    sqlite3_close(db);
  }
  exit(1);
}

static void exec_sql(sqlite3 *db, const char *sql) {
  char *errmsg = NULL;
  int rc = sqlite3_exec(db, sql, NULL, NULL, &errmsg);
  if (rc != SQLITE_OK) {
    fprintf(stderr, "mk_v1_fixtures: exec failed (rc=%d): %s\nSQL:\n%s\n",
            rc, errmsg ? errmsg : "unknown", sql);
    sqlite3_free(errmsg);
    sqlite3_close(db);
    exit(1);
  }
}

static sqlite3 *open_fresh_db(const char *dir, const char *name) {
  char path[1024];
  int n = snprintf(path, sizeof(path), "%s/%s", dir, name);
  if (n < 0 || (size_t)n >= sizeof(path)) {
    fprintf(stderr, "mk_v1_fixtures: path too long\n");
    exit(1);
  }
  (void)remove(path);
  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(path, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, path, rc);
  }
  exec_sql(db, "PRAGMA foreign_keys = ON;");
  exec_sql(db, "PRAGMA journal_mode = DELETE;");
  return db;
}

static const char *V1_SCHEMA_CORE =
    "CREATE TABLE repos ("
    "  id TEXT PRIMARY KEY,"
    "  working_path TEXT NOT NULL UNIQUE,"
    "  upstream_url TEXT NOT NULL,"
    "  fork_url TEXT,"
    "  default_branch TEXT NOT NULL DEFAULT 'main',"
    "  created_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE runs ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL REFERENCES repos(id) ON DELETE CASCADE,"
    "  branch TEXT NOT NULL,"
    "  head_sha TEXT NOT NULL,"
    "  base_sha TEXT NOT NULL,"
    "  submitted_head_sha TEXT,"
    "  status TEXT NOT NULL DEFAULT 'pending',"
    "  pr_url TEXT,"
    "  pr_state TEXT,"
    "  ci_ready_at INTEGER,"
    "  parked_ms INTEGER,"
    "  local_only INTEGER NOT NULL DEFAULT 0,"
    "  changeset_id TEXT,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE step_results ("
    "  id TEXT PRIMARY KEY,"
    "  run_id TEXT NOT NULL REFERENCES runs(id) ON DELETE CASCADE,"
    "  step_name TEXT NOT NULL,"
    "  step_order INTEGER NOT NULL,"
    "  status TEXT NOT NULL DEFAULT 'pending',"
    "  exit_code INTEGER,"
    "  duration_ms INTEGER,"
    "  findings_json TEXT,"
    "  carried_from TEXT"
    ");"
    "CREATE TABLE step_rounds ("
    "  id TEXT PRIMARY KEY,"
    "  step_result_id TEXT NOT NULL REFERENCES step_results(id) ON DELETE CASCADE,"
    "  round INTEGER NOT NULL,"
    "  trigger_type TEXT NOT NULL,"
    "  findings_json TEXT,"
    "  global_config_yaml BLOB,"
    "  repo_config_yaml BLOB,"
    "  fix_summary TEXT,"
    "  duration_ms INTEGER NOT NULL,"
    "  created_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_changesets ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL,"
    "  branch TEXT NOT NULL,"
    "  default_branch TEXT NOT NULL,"
    "  mode TEXT NOT NULL,"
    "  pull_request TEXT,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_changes ("
    "  id TEXT PRIMARY KEY,"
    "  repo_id TEXT NOT NULL,"
    "  intent TEXT NOT NULL,"
    "  authors_and_fixers_json TEXT NOT NULL,"
    "  active_changeset_id TEXT,"
    "  bundle_order INTEGER NOT NULL DEFAULT 0,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_run_swept_changes ("
    "  run_id TEXT NOT NULL,"
    "  changeset_id TEXT NOT NULL,"
    "  repo_id TEXT NOT NULL,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (run_id, change_id)"
    ");"
    "CREATE TABLE domain_change_defects ("
    "  seq INTEGER PRIMARY KEY AUTOINCREMENT,"
    "  id TEXT NOT NULL UNIQUE,"
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  attributed_changes_json TEXT NOT NULL,"
    "  origin_run_ids_json TEXT NOT NULL,"
    "  root_causes_json TEXT NOT NULL,"
    "  content_key TEXT NOT NULL,"
    "  repair_introduced INTEGER NOT NULL DEFAULT 0,"
    "  instance_closure_json TEXT,"
    "  systemic_closure_json TEXT,"
    "  settled INTEGER NOT NULL DEFAULT 0,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_change_defect_attributions ("
    "  defect_id TEXT NOT NULL REFERENCES domain_change_defects(id) ON DELETE CASCADE,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (defect_id, change_id)"
    ");"
    "CREATE TABLE domain_two_part_closures ("
    "  defect_id TEXT PRIMARY KEY REFERENCES domain_change_defects(id) ON DELETE CASCADE,"
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  instance_closure_json TEXT NOT NULL,"
    "  systemic_closure_json TEXT NOT NULL,"
    "  created_at INTEGER NOT NULL,"
    "  updated_at INTEGER NOT NULL"
    ");"
    "CREATE TABLE domain_standing_closures ("
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  state TEXT NOT NULL,"
    "  closure_json TEXT,"
    "  seen_occurrences_json TEXT NOT NULL,"
    "  watermark_json TEXT,"
    "  churn_threshold INTEGER NOT NULL,"
    "  clean_verifications INTEGER NOT NULL DEFAULT 0,"
    "  last_reopen_rationale TEXT,"
    "  updated_at INTEGER NOT NULL,"
    "  PRIMARY KEY (repo_id, defect_class, defect_scope)"
    ");"
    "CREATE TABLE domain_churn_watermarks ("
    "  repo_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  acknowledged_count INTEGER NOT NULL,"
    "  acknowledged_by TEXT NOT NULL,"
    "  rationale TEXT NOT NULL,"
    "  updated_at INTEGER NOT NULL,"
    "  PRIMARY KEY (repo_id, defect_class, defect_scope)"
    ");"
    "CREATE TABLE domain_gate_escapes ("
    "  seq INTEGER PRIMARY KEY AUTOINCREMENT,"
    "  id TEXT NOT NULL UNIQUE,"
    "  repo_id TEXT NOT NULL,"
    "  changeset_id TEXT NOT NULL,"
    "  defect_class TEXT NOT NULL DEFAULT '',"
    "  defect_scope TEXT NOT NULL DEFAULT '',"
    "  description TEXT NOT NULL,"
    "  recorded_at INTEGER NOT NULL"
    ");";

static const char *V1_SCHEMA_ESCAPE_CHANGES =
    "CREATE TABLE domain_gate_escape_changes ("
    "  escape_id TEXT NOT NULL REFERENCES domain_gate_escapes(id) ON DELETE CASCADE,"
    "  change_id TEXT NOT NULL,"
    "  PRIMARY KEY (escape_id, change_id)"
    ");";

static void init_full_schema(sqlite3 *db) {
  exec_sql(db, V1_SCHEMA_CORE);
  exec_sql(db, V1_SCHEMA_ESCAPE_CHANGES);
}

static void insert_step_round_with_blobs(
    sqlite3 *db,
    const char *id,
    const char *step_result_id,
    int round_num,
    const char *trigger_type,
    const char *findings_json,
    const char *global_yaml,
    const char *repo_yaml,
    const char *fix_summary,
    int duration_ms,
    long long created_at) {
  const char *sql =
      "INSERT INTO step_rounds "
      "(id, step_result_id, round, trigger_type, findings_json, global_config_yaml, repo_config_yaml, fix_summary, duration_ms, created_at) "
      "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10);";
  sqlite3_stmt *stmt = NULL;
  int rc = sqlite3_prepare_v2(db, sql, -1, &stmt, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, "prepare insert_step_round_with_blobs", rc);
  }
  sqlite3_bind_text(stmt, 1, id, -1, SQLITE_STATIC);
  sqlite3_bind_text(stmt, 2, step_result_id, -1, SQLITE_STATIC);
  sqlite3_bind_int(stmt, 3, round_num);
  sqlite3_bind_text(stmt, 4, trigger_type, -1, SQLITE_STATIC);
  if (findings_json) {
    sqlite3_bind_text(stmt, 5, findings_json, -1, SQLITE_STATIC);
  } else {
    sqlite3_bind_null(stmt, 5);
  }
  if (global_yaml) {
    sqlite3_bind_blob(stmt, 6, global_yaml, (int)strlen(global_yaml), SQLITE_STATIC);
  } else {
    sqlite3_bind_null(stmt, 6);
  }
  if (repo_yaml) {
    sqlite3_bind_blob(stmt, 7, repo_yaml, (int)strlen(repo_yaml), SQLITE_STATIC);
  } else {
    sqlite3_bind_null(stmt, 7);
  }
  if (fix_summary) {
    sqlite3_bind_text(stmt, 8, fix_summary, -1, SQLITE_STATIC);
  } else {
    sqlite3_bind_null(stmt, 8);
  }
  sqlite3_bind_int(stmt, 9, duration_ms);
  sqlite3_bind_int64(stmt, 10, created_at);
  rc = sqlite3_step(stmt);
  sqlite3_finalize(stmt);
  if (rc != SQLITE_DONE) {
    die_sql(db, "step insert_step_round_with_blobs", rc);
  }
}

static void build_valid_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_valid.sqlite3");
  init_full_schema(db);

  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/service-a', '/tmp/fixture-service-a', 'https://github.com/acme/service-a.git', 'main', 1765000000),"
    "('acme/service-b', '/tmp/fixture-service-b', 'https://github.com/acme/service-b.git', 'main', 1765000000);");

  exec_sql(db,
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-a-old', 'acme/service-a', 'feat/old-cleanup', 'main', 'single-implicit', 'https://github.com/acme/service-a/pull/10', 1766112000, 1766112500),"
    "('cs-a-30d', 'acme/service-a', 'feat/parser-hardening', 'main', 'single-implicit', 'https://github.com/acme/service-a/pull/11', 1768704000, 1768704500),"
    "('cs-a-7d', 'acme/service-a', 'feat/bundle-7d', 'main', 'manifest-multi-change', 'https://github.com/acme/service-a/pull/12', 1769827200, 1769827900),"
    "('cs-b-7d', 'acme/service-b', 'feat/clean-b', 'main', 'single-implicit', 'https://github.com/acme/service-b/pull/3', 1769913600, 1769914000);");

  exec_sql(db,
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-a-old', 'acme/service-a', 'Remove deprecated config parser fallback', '[\"alice\"]', 'cs-a-old', 0, 1766112000, 1766112500),"
    "('chg-a-30d', 'acme/service-a', 'Enforce strict boundary decoding for request payloads', '[\"alice\"]', 'cs-a-30d', 0, 1768704000, 1768704500),"
    "('chg-a-7d-clean', 'acme/service-a', 'Add deterministic pagination header formatter', '[\"bob\"]', 'cs-a-7d', 0, 1769827200, 1769827900),"
    "('chg-a-7d-dirty', 'acme/service-a', 'Reject stale replay tokens on session resume', '[\"alice\",\"fixer-bot\"]', 'cs-a-7d', 1, 1769827200, 1769827900),"
    "('chg-b-7d', 'acme/service-b', 'Add read-only health summary endpoint', '[\"carol\"]', 'cs-b-7d', 0, 1769913600, 1769914000);");

  exec_sql(db,
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-a-old', 'acme/service-a', 'feat/old-cleanup', '1111111111111111111111111111111111111111', '0000000000000000000000000000000000000001', '1111111111111111111111111111111111111111', 'completed', 'https://github.com/acme/service-a/pull/10', 'merged', 1766112400, 0, 0, 'cs-a-old', 1766112000, 1766112500),"
    "('run-a-30d', 'acme/service-a', 'feat/parser-hardening', '2222222222222222222222222222222222222222', '0000000000000000000000000000000000000002', '2222222222222222222222222222222222222222', 'completed', 'https://github.com/acme/service-a/pull/11', 'merged', 1768704400, 5000, 0, 'cs-a-30d', 1768704000, 1768704500),"
    "('run-a-7d', 'acme/service-a', 'feat/bundle-7d', '3333333333333333333333333333333333333333', '0000000000000000000000000000000000000003', '3333333333333333333333333333333333333333', 'checks_passed', 'https://github.com/acme/service-a/pull/12', 'open', 1769827800, 2000, 0, 'cs-a-7d', 1769827200, 1769827900),"
    "('run-b-7d', 'acme/service-b', 'feat/clean-b', '4444444444444444444444444444444444444444', '0000000000000000000000000000000000000004', '4444444444444444444444444444444444444444', 'completed', 'https://github.com/acme/service-b/pull/3', 'merged', 1769913900, 0, 0, 'cs-b-7d', 1769913600, 1769914000);");

  exec_sql(db,
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-a-old', 'cs-a-old', 'acme/service-a', 'chg-a-old'),"
    "('run-a-30d', 'cs-a-30d', 'acme/service-a', 'chg-a-30d'),"
    "('run-a-7d', 'cs-a-7d', 'acme/service-a', 'chg-a-7d-clean'),"
    "('run-a-7d', 'cs-a-7d', 'acme/service-a', 'chg-a-7d-dirty'),"
    "('run-b-7d', 'cs-b-7d', 'acme/service-b', 'chg-b-7d');");

  exec_sql(db,
    "INSERT INTO step_results (id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, carried_from) VALUES "
    "('sr-a-old-rev', 'run-a-old', 'review', 1, 'passed', 0, 15000, NULL, NULL),"
    "('sr-a-30d-rev', 'run-a-30d', 'review', 1, 'passed', 0, 25000, NULL, NULL),"
    "('sr-a-7d-rev', 'run-a-7d', 'review', 1, 'passed', 0, 40000, NULL, NULL),"
    "('sr-a-7d-ver', 'run-a-7d', 'verify', 2, 'passed', 0, 18000, NULL, NULL),"
    "('sr-b-7d-rev', 'run-b-7d', 'review', 1, 'passed', 0, 12000, NULL, NULL);");

  insert_step_round_with_blobs(db,
    "rnd-a-30d-1", "sr-a-30d-rev", 1, "initial",
    "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}",
    "harness: antigravity\nlog_level: info\n",
    "commands:\n  test: make test\n",
    NULL, 12000, 1768704100);
  insert_step_round_with_blobs(db,
    "rnd-a-30d-2", "sr-a-30d-rev", 2, "auto_fix",
    NULL,
    NULL,
    NULL,
    "fixed parser boundary check", 13000, 1768704250);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-1", "sr-a-7d-rev", 1, "initial",
    "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}",
    "harness: antigravity\n",
    "commands:\n  verify: make check\n",
    NULL, 15000, 1769827300);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-2", "sr-a-7d-rev", 2, "auto_fix",
    NULL,
    NULL,
    NULL,
    "tightened replay nonce check", 12000, 1769827500);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-3", "sr-a-7d-rev", 3, "user_fix",
    NULL,
    NULL,
    NULL,
    "added structural replay guard", 13000, 1769827700);

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-a-1', 'acme/service-a', 'unvalidated-boundary-input', 'file:src/parser.rs', '[\"chg-a-30d\"]', '[\"run-a-30d\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Boundary parser accepted unvalidated raw fields without strict decoder\"}]', "
    "'ck-def-a-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"axi\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"active\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
    "1, 1768704150, 1768704450),"
    "('def-a-2', 'acme/service-a', 'missing-exhaustiveness', 'file:src/session.rs', '[\"chg-a-7d-dirty\"]', '[\"run-a-7d\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Replay state match skipped expired branch handling\"}]', "
    "'ck-def-a-2', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/session.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive-cli\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "1, 1769827400, 1769827800),"
    "('def-a-3', 'acme/service-a', 'concurrency-race', 'dir:src/locks', '[\"chg-a-30d\"]', '[\"run-a-30d\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Lock acquisition raced with stale cleanup on second occurrence\"}]', "
    "'ck-def-a-3', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"concurrency-race\",\"defect_scope\":\"dir:src/locks\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"expired\"}', "
    "1, 1768704200, 1768704480),"
    "('def-a-4', 'acme/service-a', 'vacuous-assertion', 'rule:verify-claim-contract', '[\"chg-a-7d-dirty\"]', '[\"run-a-7d\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Assertion checked status code without checking response body\"}]', "
    "'ck-def-a-4', 1, "
    "'{\"kind\":\"scoped-shipped-exception\",\"repo\":\"acme/service-a\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"human-owner\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Bounded legacy endpoint exception scheduled for next milestone cleanup\",\"attributed_changes\":[\"chg-a-7d-dirty\"]}', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"human-owner\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
    "1, 1769827550, 1769827850);");

  exec_sql(db,
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-a-1', 'chg-a-30d'),"
    "('def-a-2', 'chg-a-7d-dirty'),"
    "('def-a-3', 'chg-a-30d'),"
    "('def-a-4', 'chg-a-7d-dirty');");

  exec_sql(db,
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-a-1', 'acme/service-a', 'unvalidated-boundary-input', 'file:src/parser.rs', "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"axi\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"active\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
    "1768704450, 1768704450),"
    "('def-a-2', 'acme/service-a', 'missing-exhaustiveness', 'file:src/session.rs', "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/session.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive-cli\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "1769827800, 1769827800),"
    "('def-a-3', 'acme/service-a', 'concurrency-race', 'dir:src/locks', "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"concurrency-race\",\"defect_scope\":\"dir:src/locks\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"expired\"}', "
    "1768704480, 1768704480),"
    "('def-a-4', 'acme/service-a', 'vacuous-assertion', 'rule:verify-claim-contract', "
    "'{\"kind\":\"scoped-shipped-exception\",\"repo\":\"acme/service-a\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"human-owner\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Bounded legacy endpoint exception scheduled for next milestone cleanup\",\"attributed_changes\":[\"chg-a-7d-dirty\"]}', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"human-owner\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
    "1769827850, 1769827850);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/service-a', 'unvalidated-boundary-input', 'file:src/parser.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"axi\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"active\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
    "'[[\"chg-a-30d\"]]', NULL, 3, 2, NULL, 1768704450),"
    "('acme/service-a', 'missing-exhaustiveness', 'file:src/session.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/session.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive-cli\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-a-7d-dirty\"]]', NULL, 3, 0, NULL, 1769827800),"
    "('acme/service-a', 'concurrency-race', 'dir:src/locks', 'deferred-expired', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/service-a\",\"defect_class\":\"concurrency-race\",\"defect_scope\":\"dir:src/locks\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"expired\"}', "
    "'[[\"chg-a-old\"],[\"chg-a-30d\"]]', "
    "'{\"acknowledged_count\":2,\"acknowledged_by\":\"owner-1\",\"rationale\":\"Owner reviewed chronic lock churn and scheduled structural refactor\"}', "
    "2, 0, NULL, 1768704480),"
    "('acme/service-a', 'vacuous-assertion', 'rule:verify-claim-contract', 'owner-accepted-risk', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"human-owner\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
    "'[[\"chg-a-7d-dirty\"]]', NULL, 3, 0, NULL, 1769827850);");

  exec_sql(db,
    "INSERT INTO domain_churn_watermarks "
    "(repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at) VALUES "
    "('acme/service-a', 'concurrency-race', 'dir:src/locks', 2, 'owner-1', 'Owner reviewed chronic lock churn and scheduled structural refactor', 1768704480);");

  exec_sql(db,
    "INSERT INTO domain_gate_escapes "
    "(id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES "
    "('esc-a-1', 'acme/service-a', 'cs-a-30d', 'unvalidated-boundary-input', 'file:src/parser.rs', 'Post-merge edge case with empty UTF-8 payload escaped gate review', 1768800000);");

  exec_sql(db,
    "INSERT INTO domain_gate_escape_changes (escape_id, change_id) VALUES "
    "('esc-a-1', 'chg-a-30d');");

  sqlite3_close(db);
}

static void build_empty_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_empty.sqlite3");
  init_full_schema(db);
  sqlite3_close(db);
}

static void build_missing_table_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_missing_table.sqlite3");
  exec_sql(db, V1_SCHEMA_CORE);
  sqlite3_close(db);
}

static void seed_single_passed_repo(sqlite3 *db) {
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/corrupt-demo', '/tmp/fixture-corrupt', 'https://github.com/acme/corrupt-demo.git', 'main', 1769000000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-c-1', 'acme/corrupt-demo', 'feat/c1', 'main', 'single-implicit', 'https://github.com/acme/corrupt-demo/pull/1', 1769000000, 1769000100);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-c-1', 'acme/corrupt-demo', 'Fixture change for fail-closed validation', '[\"alice\"]', 'cs-c-1', 0, 1769000000, 1769000100);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, status, pr_url, pr_state, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-c-1', 'acme/corrupt-demo', 'feat/c1', '5555555555555555555555555555555555555555', '0000000000000000000000000000000000000005', 'completed', 'https://github.com/acme/corrupt-demo/pull/1', 'merged', 0, 'cs-c-1', 1769000000, 1769000100);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-c-1', 'cs-c-1', 'acme/corrupt-demo', 'chg-c-1');");
}

static void build_corrupt_sm1_state_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_sm1_state.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'bogus-state', NULL, '[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_prose_reminder_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_prose_reminder.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"prose-reminder\"],\"elimination_state\":\"active\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_self_certified_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_self_certified.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-sc-1', 'acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Missing match arm\"}]', 'ck-sc-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"alice\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"active\"}', "
    "1, 1769000050, 1769000100);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-sc-1', 'chg-c-1');"
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"alice\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"active\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_deferred_2occ_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_deferred_2occ.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-c-1\"],[\"chg-c-2\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_attr_mismatch_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_attr_mismatch.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-am-1', 'acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Missing attribution row\"}]', 'ck-am-1', 0, NULL, NULL, 0, 1769000050, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_unpassed_escape_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_unpassed_escape.sqlite3");
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/corrupt-demo', '/tmp/fixture-corrupt', 'https://github.com/acme/corrupt-demo.git', 'main', 1769000000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-unpassed', 'acme/corrupt-demo', 'feat/unpassed', 'main', 'single-implicit', NULL, 1769000000, 1769000100);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-u-1', 'acme/corrupt-demo', 'Unpassed change fixture', '[\"alice\"]', 'cs-unpassed', 0, 1769000000, 1769000100);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, status, pr_url, pr_state, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-u-1', 'acme/corrupt-demo', 'feat/unpassed', '6666666666666666666666666666666666666666', '0000000000000000000000000000000000000006', 'failed', NULL, NULL, 1, 'cs-unpassed', 1769000000, 1769000100);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-u-1', 'cs-unpassed', 'acme/corrupt-demo', 'chg-u-1');"
    "INSERT INTO domain_gate_escapes (id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES "
    "('esc-bad-1', 'acme/corrupt-demo', 'cs-unpassed', 'missing-exhaustiveness', 'file:src/lib.rs', 'Escape on unpassed changeset must fail closed', 1769000200);"
    "INSERT INTO domain_gate_escape_changes (escape_id, change_id) VALUES ('esc-bad-1', 'chg-u-1');");
  sqlite3_close(db);
}

static void build_corrupt_synthetic_scope_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_synthetic_scope.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-syn-1', 'acme/corrupt-demo', '', 'verify/test-verdict', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Synthetic scope must be rejected\"}]', 'ck-syn-1', 0, NULL, NULL, 0, 1769000050, 1769000100);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-syn-1', 'chg-c-1');");
  sqlite3_close(db);
}

static void build_corrupt_unscoped_unclassified_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_unscoped_unclassified.sqlite3");
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-uu-1', 'acme/corrupt-demo', '', '', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Both class and scope empty must be rejected\"}]', 'ck-uu-1', 0, NULL, NULL, 0, 1769000050, 1769000100);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-uu-1', 'chg-c-1');");
  sqlite3_close(db);
}

int main(int argc, char **argv) {
  if (argc != 2 || !argv[1] || argv[1][0] == '\0') {
    fprintf(stderr, "usage: mk_v1_fixtures <out-dir>\n");
    return 2;
  }
  const char *out_dir = argv[1];
  build_valid_db(out_dir);
  build_empty_db(out_dir);
  build_missing_table_db(out_dir);
  build_corrupt_sm1_state_db(out_dir);
  build_corrupt_prose_reminder_db(out_dir);
  build_corrupt_self_certified_db(out_dir);
  build_corrupt_deferred_2occ_db(out_dir);
  build_corrupt_attr_mismatch_db(out_dir);
  build_corrupt_unpassed_escape_db(out_dir);
  build_corrupt_synthetic_scope_db(out_dir);
  build_corrupt_unscoped_unclassified_db(out_dir);
  return 0;
}
