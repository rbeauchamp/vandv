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

static sqlite3 *open_fresh_db(const char *dir, const char *name, int use_wal) {
  char path[1024];
  char wal[1032];
  char shm[1032];
  int n = snprintf(path, sizeof(path), "%s/%s", dir, name);
  if (n < 0 || (size_t)n >= sizeof(path)) {
    fprintf(stderr, "mk_v1_fixtures: path too long\n");
    exit(1);
  }
  snprintf(wal, sizeof(wal), "%s-wal", path);
  snprintf(shm, sizeof(shm), "%s-shm", path);
  (void)remove(path);
  (void)remove(wal);
  (void)remove(shm);
  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(path, &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, path, rc);
  }
  exec_sql(db, "PRAGMA foreign_keys = ON;");
  if (use_wal) {
    exec_sql(db, "PRAGMA journal_mode = WAL;");
  } else {
    exec_sql(db, "PRAGMA journal_mode = DELETE;");
  }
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
  sqlite3 *db = open_fresh_db(dir, "v1_valid.sqlite3", 1);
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
    "('cs-b-7d', 'acme/service-b', 'feat/clean-b', 'main', 'single-implicit', 'https://github.com/acme/service-b/pull/3', 1769913600, 1769914000),"
    "('cs-b-7d-edit', 'acme/service-b', 'feat/doc-edit-b', 'main', 'single-implicit', 'https://github.com/acme/service-b/pull/4', 1769917200, 1769917600);");

  exec_sql(db,
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-a-old', 'acme/service-a', 'Remove deprecated config parser fallback', '[\"alice\"]', 'cs-a-old', 0, 1766112000, 1766112500),"
    "('chg-a-30d', 'acme/service-a', 'Enforce strict boundary decoding for request payloads', '[\"alice\"]', 'cs-a-30d', 0, 1768704000, 1768704500),"
    "('chg-a-7d-clean', 'acme/service-a', 'Add deterministic pagination header formatter', '[\"bob\"]', 'cs-a-7d', 0, 1769827200, 1769827900),"
    "('chg-a-7d-dirty', 'acme/service-a', 'Reject stale replay tokens on session resume', '[\"alice\",\"fixer-bot\"]', 'cs-a-7d', 1, 1769827200, 1769827900),"
    "('chg-b-7d', 'acme/service-b', 'Add read-only health summary endpoint', '[]', 'cs-b-7d', 0, 1769913600, 1769914000),"
    "('chg-b-7d-edit', 'acme/service-b', 'Sync API reference table with new endpoint', '[\"carol\"]', 'cs-b-7d-edit', 0, 1769917200, 1769917600);");

  exec_sql(db,
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-a-old', 'acme/service-a', 'feat/old-cleanup', '1111111111111111111111111111111111111111', '0000000000000000000000000000000000000001', '1111111111111111111111111111111111111111', 'completed', 'https://github.com/acme/service-a/pull/10', 'merged', 1766112400, 0, 0, 'cs-a-old', 1766112000, 1766112500),"
    "('run-a-30d', 'acme/service-a', 'feat/parser-hardening', '2222222222222222222222222222222222222222', '0000000000000000000000000000000000000002', '2222222222222222222222222222222222222222', 'completed', 'https://github.com/acme/service-a/pull/11', 'merged', 1768704400, 5000, 0, 'cs-a-30d', 1768704000, 1768704500),"
    "('run-a-7d', 'acme/service-a', 'feat/bundle-7d', '3333333333333333333333333333333333333333', '0000000000000000000000000000000000000003', '3333333333333333333333333333333333333333', 'checks_passed', 'https://github.com/acme/service-a/pull/12', 'open', 1769827800, 2000, 0, 'cs-a-7d', 1769827200, 1769827900),"
    "('run-b-7d', 'acme/service-b', 'feat/clean-b', '4444444444444444444444444444444444444444', '0000000000000000000000000000000000000004', '4444444444444444444444444444444444444444', 'completed', 'https://github.com/acme/service-b/pull/3', 'merged', 1769913900, 0, 0, 'cs-b-7d', 1769913600, 1769914000),"
    "('run-b-7d-edit', 'acme/service-b', 'feat/doc-edit-b', '4555555555555555555555555555555555555555', '0000000000000000000000000000000000000004', '4555555555555555555555555555555555555555', 'completed', 'https://github.com/acme/service-b/pull/4', 'merged', 1769917500, 0, 0, 'cs-b-7d-edit', 1769917200, 1769917600);");

  exec_sql(db,
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-a-old', 'cs-a-old', 'acme/service-a', 'chg-a-old'),"
    "('run-a-30d', 'cs-a-30d', 'acme/service-a', 'chg-a-30d'),"
    "('run-a-7d', 'cs-a-7d', 'acme/service-a', 'chg-a-7d-clean'),"
    "('run-a-7d', 'cs-a-7d', 'acme/service-a', 'chg-a-7d-dirty'),"
    "('run-b-7d-review-1', 'cs-b-7d', 'acme/service-b', 'chg-b-7d'),"
    "('run-b-7d-edit', 'cs-b-7d-edit', 'acme/service-b', 'chg-b-7d-edit');");

  exec_sql(db,
    "INSERT INTO step_results (id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, carried_from) VALUES "
    "('sr-a-old-rev', 'run-a-old', 'review', 1, 'passed', 0, 15000, NULL, NULL),"
    "('sr-a-30d-rev', 'run-a-30d', 'review', 1, 'passed', 0, 25000, NULL, NULL),"
    "('sr-a-7d-rev', 'run-a-7d', 'review', 1, 'passed', 0, 40000, NULL, NULL),"
    "('sr-a-7d-ver', 'run-a-7d', 'verify', 2, 'passed', 0, 18000, NULL, NULL),"
    "('sr-b-7d-rev', 'run-b-7d', 'review', 1, 'passed', 0, 8000, NULL, NULL),"
    "('sr-b-7d-doc', 'run-b-7d', 'document', 2, 'passed', 0, 4000, NULL, NULL),"
    "('sr-b-7d-edit-doc', 'run-b-7d-edit', 'document', 1, 'passed', 0, 6000, NULL, NULL);");

  insert_step_round_with_blobs(db,
    "rnd-a-30d-1", "sr-a-30d-rev", 1, "initial",
    "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}",
    "harness: antigravity\nlog_level: info\n",
    "commands:\n  test: make test\n",
    NULL, 12000, 1768704100);
  insert_step_round_with_blobs(db,
    "rnd-a-30d-2", "sr-a-30d-rev", 2, "auto_fix",
    NULL, NULL, NULL,
    "fixed parser boundary check", 13000, 1768704250);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-1", "sr-a-7d-rev", 1, "initial",
    "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}",
    "harness: antigravity\n",
    "commands:\n  verify: make check\n",
    NULL, 15000, 1769827300);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-2", "sr-a-7d-rev", 2, "auto_fix",
    NULL, NULL, NULL,
    "tightened replay nonce check", 12000, 1769827500);
  insert_step_round_with_blobs(db,
    "rnd-a-7d-3", "sr-a-7d-rev", 3, "user_fix",
    NULL, NULL, NULL,
    "added structural replay guard", 13000, 1769827700);
  insert_step_round_with_blobs(db,
    "rnd-b-7d-doc-1", "sr-b-7d-doc", 1, "initial",
    NULL, NULL, NULL,
    "no changes applied", 4000, 1769913800);
  insert_step_round_with_blobs(db,
    "rnd-b-7d-edit-doc-1", "sr-b-7d-edit-doc", 1, "initial",
    NULL, NULL, NULL,
    "changes applied", 6000, 1769917400);

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-a-1', 'acme/service-a', 'unvalidated-boundary-input', 'file:src/parser.rs', '[\"chg-a-30d\"]', '[\"run-a-30d\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Boundary parser accepted unvalidated raw fields without strict decoder\"}]', "
    "'ck-def-a-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"auto_yes\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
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
    "'{\"kind\":\"scoped-shipped-exception\",\"repo\":\"acme/service-a\",\"owner_actor\":\"coord-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Bounded legacy endpoint exception scheduled for next milestone cleanup\",\"attributed_changes\":[\"chg-a-7d-dirty\"]}', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"coord-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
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
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"auto_yes\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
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
    "'{\"kind\":\"scoped-shipped-exception\",\"repo\":\"acme/service-a\",\"owner_actor\":\"coord-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Bounded legacy endpoint exception scheduled for next milestone cleanup\",\"attributed_changes\":[\"chg-a-7d-dirty\"]}', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"coord-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
    "1769827850, 1769827850);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/service-a', 'unvalidated-boundary-input', 'file:src/parser.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/service-a\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/parser.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"auto_yes\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\",\"landed_commit\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"}', "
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
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"acme/service-a\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"rule:verify-claim-contract\",\"owner_actor\":\"coord-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepts bounded residual risk on deprecated endpoint verification\",\"acceptance_state\":\"active\"}', "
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

  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);
}

static void build_wal_uncheckpointed_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_wal_live.sqlite3", 1);
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/wal-live', '/tmp/fixture-wal-live', 'https://github.com/acme/wal-live.git', 'main', 1769000000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-w-1', 'acme/wal-live', 'feat/wal-1', 'main', 'single-implicit', 'https://github.com/acme/wal-live/pull/1', 1769000000, 1769000100);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-w-1', 'acme/wal-live', 'Checkpointed base change', '[\"alice\"]', 'cs-w-1', 0, 1769000000, 1769000100);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, status, pr_url, pr_state, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-w-1', 'acme/wal-live', 'feat/wal-1', '7777777777777777777777777777777777777777', '0000000000000000000000000000000000000007', 'completed', 'https://github.com/acme/wal-live/pull/1', 'merged', 0, 'cs-w-1', 1769000000, 1769000100);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-w-1', 'cs-w-1', 'acme/wal-live', 'chg-w-1');");
  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");

  int persist = 1;
  int rc = sqlite3_file_control(db, "main", SQLITE_FCNTL_PERSIST_WAL, &persist);
  if (rc != SQLITE_OK) {
    die_sql(db, "SQLITE_FCNTL_PERSIST_WAL", rc);
  }
  exec_sql(db, "PRAGMA wal_autocheckpoint = 0;");
  exec_sql(db,
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-w-2', 'acme/wal-live', 'feat/wal-2', 'main', 'single-implicit', 'https://github.com/acme/wal-live/pull/2', 1769900000, 1769900100);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-w-2', 'acme/wal-live', 'Uncheckpointed WAL-only change', '[]', 'cs-w-2', 0, 1769900000, 1769900100);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, status, pr_url, pr_state, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-w-2', 'acme/wal-live', 'feat/wal-2', '8888888888888888888888888888888888888888', '0000000000000000000000000000000000000008', 'completed', 'https://github.com/acme/wal-live/pull/2', 'merged', 0, 'cs-w-2', 1769900000, 1769900100);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-w-2', 'cs-w-2', 'acme/wal-live', 'chg-w-2');");
  sqlite3_close(db);

  char shm_path[1032];
  snprintf(shm_path, sizeof(shm_path), "%s/v1_wal_live.sqlite3-shm", dir);
  (void)remove(shm_path);
}

static void build_empty_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_empty.sqlite3", 1);
  init_full_schema(db);
  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);
}

static void build_missing_table_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_missing_table.sqlite3", 0);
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
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_sm1_state.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'bogus-state', NULL, '[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_prose_reminder_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_prose_reminder.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"prose-reminder\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_self_certified_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_self_certified.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-sc-1', 'acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Missing match arm\"}]', 'ck-sc-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"alice\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769000050, 1769000100);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-sc-1', 'chg-c-1');"
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"alice\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_deferred_2occ_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_deferred_2occ.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-c-2', 'acme/corrupt-demo', 'Second change for deferral-expiry irreversibility fixture', '[\"alice\"]', NULL, 0, 1769000050, 1769000100);"
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-c-1\"],[\"chg-c-2\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_attr_mismatch_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_attr_mismatch.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-am-1', 'acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Missing attribution row\"}]', 'ck-am-1', 0, NULL, NULL, 0, 1769000050, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_unpassed_escape_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_unpassed_escape.sqlite3", 0);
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

static void build_legacy_scopes_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_legacy_scopes.sqlite3", 1);
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/legacy-scopes', '/tmp/fixture-legacy-scopes', 'https://github.com/acme/legacy-scopes.git', 'main', 1769800000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-leg-1', 'acme/legacy-scopes', 'feat/legacy-scopes', 'main', 'single-implicit', 'https://github.com/acme/legacy-scopes/pull/1', 1769827200, 1769827900);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-leg-1', 'acme/legacy-scopes', 'Import legacy multi-path, prose, glob, brace, and historical v1 scopes', '[\"alice\"]', 'cs-leg-1', 0, 1769827200, 1769827900);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-leg-1', 'acme/legacy-scopes', 'feat/legacy-scopes', 'a111111111111111111111111111111111111111', '0000000000000000000000000000000000000001', 'a111111111111111111111111111111111111111', 'completed', 'https://github.com/acme/legacy-scopes/pull/1', 'merged', 1769827800, 0, 0, 'cs-leg-1', 1769827200, 1769827900);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-leg-1', 'cs-leg-1', 'acme/legacy-scopes', 'chg-leg-1');");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-leg-1', 'acme/legacy-scopes', '', 'README.md,SUPPORT.md,skills/vandv', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"spec\",\"summary\":\"Multi-file comma-separated legacy doc scope\"}]', 'ck-leg-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"README.md,SUPPORT.md,skills/vandv\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769827300, 1769827700),"
    "('def-leg-2', 'acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml / section', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Compound review scope with slash separator\"}]', 'ck-leg-2', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml / section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "1, 1769827310, 1769827710),"
    "('def-leg-3', 'acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml,section', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Distinct legacy scope sharing slug with slash variant\"}]', 'ck-leg-3', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml,section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "1, 1769827320, 1769827720);");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-leg-4', 'acme/legacy-scopes', 'missing-exhaustiveness', 'src/api/*.ts', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Glob wildcard legacy scope\"}]', 'ck-leg-4', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"src/api/*.ts\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "1, 1769827330, 1769827730),"
    "('def-leg-5', 'acme/legacy-scopes', 'proof-hole-or-vacuous-spec', 'spec/{A,B}.lean', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"spec\",\"summary\":\"Brace expansion legacy scope\"}]', 'ck-leg-5', 1, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"proof-hole-or-vacuous-spec\",\"defect_scope\":\"spec/{A,B}.lean\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"active\"}', "
    "1, 1769827340, 1769827740),"
    "('def-leg-6', 'acme/legacy-scopes', '', 'verify/test-verdict', '[\"chg-leg-1\"]', '[\"run-leg-1\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Pre-v2 historical synthetic verify scope quarantined under legacy prefix\"}]', 'ck-leg-6', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"verify/test-verdict\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769827350, 1769827750);");

  exec_sql(db,
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-leg-1', 'chg-leg-1'),('def-leg-2', 'chg-leg-1'),('def-leg-3', 'chg-leg-1'),"
    "('def-leg-4', 'chg-leg-1'),('def-leg-5', 'chg-leg-1'),('def-leg-6', 'chg-leg-1');");

  exec_sql(db,
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-leg-1', 'acme/legacy-scopes', '', 'README.md,SUPPORT.md,skills/vandv', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"README.md,SUPPORT.md,skills/vandv\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', 1769827700, 1769827700),"
    "('def-leg-2', 'acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml / section', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml / section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', 1769827710, 1769827710),"
    "('def-leg-3', 'acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml,section', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml,section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', 1769827720, 1769827720);");

  exec_sql(db,
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-leg-4', 'acme/legacy-scopes', 'missing-exhaustiveness', 'src/api/*.ts', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"src/api/*.ts\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', 1769827730, 1769827730),"
    "('def-leg-5', 'acme/legacy-scopes', 'proof-hole-or-vacuous-spec', 'spec/{A,B}.lean', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"proof-hole-or-vacuous-spec\",\"defect_scope\":\"spec/{A,B}.lean\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"active\"}', 1769827740, 1769827740),"
    "('def-leg-6', 'acme/legacy-scopes', '', 'verify/test-verdict', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"verify/test-verdict\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', 1769827750, 1769827750);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/legacy-scopes', '', 'README.md,SUPPORT.md,skills/vandv', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"README.md,SUPPORT.md,skills/vandv\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-leg-1\"]]', '{\"acknowledged_count\":1,\"acknowledged_by\":\"owner-1\",\"rationale\":\"Owner verified multi-file doc drift guard\"}', 3, 1, NULL, 1769827700),"
    "('acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml / section', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml / section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-leg-1\"]]', NULL, 3, 1, NULL, 1769827710),"
    "('acme/legacy-scopes', 'unvalidated-boundary-input', 'config.toml,section', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"config.toml,section\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-leg-1\"]]', NULL, 3, 1, NULL, 1769827720);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/legacy-scopes', 'missing-exhaustiveness', 'src/api/*.ts', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"src/api/*.ts\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-leg-1\"]]', NULL, 3, 0, NULL, 1769827730),"
    "('acme/legacy-scopes', 'proof-hole-or-vacuous-spec', 'spec/{A,B}.lean', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"proof-hole-or-vacuous-spec\",\"defect_scope\":\"spec/{A,B}.lean\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"guard-bloat\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-leg-1\"]]', NULL, 3, 0, NULL, 1769827740),"
    "('acme/legacy-scopes', '', 'verify/test-verdict', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/legacy-scopes\",\"defect_class\":\"\",\"defect_scope\":\"verify/test-verdict\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-leg-1\"]]', NULL, 3, 1, NULL, 1769827750);");

  exec_sql(db,
    "INSERT INTO domain_churn_watermarks "
    "(repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at) VALUES "
    "('acme/legacy-scopes', '', 'README.md,SUPPORT.md,skills/vandv', 1, 'owner-1', 'Owner verified multi-file doc drift guard', 1769827700);");

  exec_sql(db,
    "INSERT INTO domain_gate_escapes "
    "(id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES "
    "('esc-leg-1', 'acme/legacy-scopes', 'cs-leg-1', '', 'README.md,SUPPORT.md,skills/vandv', "
    "'Post-merge multi-file doc drift escaped gate review', 1769828000);"
    "INSERT INTO domain_gate_escape_changes (escape_id, change_id) VALUES "
    "('esc-leg-1', 'chg-leg-1');");

  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);
}

static void build_corrupt_scope_fixture(const char *dir, const char *fname, const char *bad_scope) {
  sqlite3 *db = open_fresh_db(dir, fname, 0);
  seed_single_passed_repo(db);
  const char *sql =
      "INSERT INTO domain_change_defects "
      "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) "
      "VALUES ('def-bad-sc-1', 'acme/corrupt-demo', '', ?1, '[\"chg-c-1\"]', '[\"run-c-1\"]', "
      "'[{\"stage\":\"check\",\"summary\":\"Unsafe legacy scope must fail closed\"}]', 'ck-bad-sc-1', 0, NULL, NULL, 0, 1769000050, 1769000100);";
  sqlite3_stmt *stmt = NULL;
  int rc = sqlite3_prepare_v2(db, sql, -1, &stmt, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, "prepare bad scope", rc);
  }
  sqlite3_bind_text(stmt, 1, bad_scope, -1, SQLITE_STATIC);
  rc = sqlite3_step(stmt);
  sqlite3_finalize(stmt);
  if (rc != SQLITE_DONE) {
    die_sql(db, "step bad scope", rc);
  }
  exec_sql(db, "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-bad-sc-1', 'chg-c-1');");
  sqlite3_close(db);
}

static void build_corrupt_unsafe_scope_dbs(const char *dir) {
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_ctrl.sqlite3", "src/app.rs\x07/bad");
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_newline.sqlite3", "src/app.rs\nline2");
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_dotdot.sqlite3", "src/../secret.rs");
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_dotdot_comma.sqlite3", "src/a.rs, ../secret.rs");
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_leading_slash.sqlite3", "/etc/passwd");
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_backslash.sqlite3", "src\\secret.rs");
  char long_scope[261];
  memset(long_scope, 'a', 260);
  long_scope[260] = '\0';
  build_corrupt_scope_fixture(dir, "v1_corrupt_scope_too_long.sqlite3", long_scope);
}

static void build_corrupt_unscoped_unclassified_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_unscoped_unclassified.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-uu-1', 'acme/corrupt-demo', '', '', '[\"chg-c-1\"]', '[\"run-c-1\"]', "
    "'[{\"stage\":\"check\",\"summary\":\"Both class and scope empty must be rejected\"}]', 'ck-uu-1', 0, NULL, NULL, 0, 1769000050, 1769000100);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES ('def-uu-1', 'chg-c-1');");
  sqlite3_close(db);
}

static void build_corrupt_older_cs_mode_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_older_cs_mode.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-c-0-older', 'acme/corrupt-demo', 'feat/c1', 'main', 'bogus-mode', NULL, 1768000000, 1768000100);");
  sqlite3_close(db);
}

static void build_corrupt_sm1_substate_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_sm1_substate.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"bogus-state\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_sm1_contradict_elim_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_sm1_contradict_elim.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'elimination-falsified', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "'[[\"chg-c-1\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_sm1_contradict_def_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_sm1_contradict_def.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-c-2', 'acme/corrupt-demo', 'Second change for deferral state contradiction fixture', '[\"alice\"]', NULL, 0, 1769000050, 1769000100);"
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/corrupt-demo', 'missing-exhaustiveness', 'file:src/lib.rs', 'deferred-expired', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"acme/corrupt-demo\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/lib.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "'[[\"chg-c-1\"],[\"chg-c-2\"]]', NULL, 3, 0, NULL, 1769000100);");
  sqlite3_close(db);
}

static void build_corrupt_untrimmed_repo_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_untrimmed_repo.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-c-space', ' acme/corrupt-demo ', 'feat/space', 'main', 'single-implicit', NULL, 1769000200, 1769000300);");
  sqlite3_close(db);
}

static void build_corrupt_untrimmed_cs_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_untrimmed_cs.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "(' cs-c-2 ', 'acme/corrupt-demo', 'feat/c2', 'main', 'single-implicit', NULL, 1769000200, 1769000300);");
  sqlite3_close(db);
}

static void build_corrupt_untrimmed_esc_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_corrupt_untrimmed_esc.sqlite3", 0);
  seed_single_passed_repo(db);
  exec_sql(db,
    "INSERT INTO domain_gate_escapes (id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES "
    "(' esc-c-1 ', 'acme/corrupt-demo', 'cs-c-1', 'missing-exhaustiveness', 'file:src/lib.rs', 'Untrimmed escape identifier must fail closed', 1769000200);"
    "INSERT INTO domain_gate_escape_changes (escape_id, change_id) VALUES (' esc-c-1 ', 'chg-c-1');");
  sqlite3_close(db);
}

static void build_fv_stage_origin_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_fv_stage_origin.sqlite3", 0);
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('acme/stage-origin', '/tmp/fixture-stage-origin', 'https://github.com/acme/stage-origin.git', 'main', 1769800000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-s-1', 'acme/stage-origin', 'feat/stage-bundle', 'main', 'manifest-multi-change', 'https://github.com/acme/stage-origin/pull/1', 1769827200, 1769827900),"
    "('cs-s-swept-only', 'acme/stage-origin', 'feat/swept-only', 'main', 'single-implicit', 'https://github.com/acme/stage-origin/pull/2', 1769900000, 1769900500);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-s-clean', 'acme/stage-origin', 'Clean sibling change in multi-change bundle', '[\"bob\"]', 'cs-s-1', 0, 1769827200, 1769827900),"
    "('chg-s-dirty', 'acme/stage-origin', 'Dirty sibling change with stage-suffixed origin run', '[\"alice\"]', 'cs-s-1', 1, 1769827200, 1769827900),"
    "('chg-s-swept', 'acme/stage-origin', 'Detached swept change with NULL active_changeset_id', '[\"carol\"]', NULL, 0, 1769900000, 1769900500);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-s-1', 'acme/stage-origin', 'feat/stage-bundle', '9111111111111111111111111111111111111111', '0000000000000000000000000000000000000009', '9111111111111111111111111111111111111111', 'completed', 'https://github.com/acme/stage-origin/pull/1', 'merged', 1769827800, 0, 0, 'cs-s-1', 1769827200, 1769827900),"
    "('run-s-2', 'acme/stage-origin', 'feat/swept-only', '9222222222222222222222222222222222222222', '0000000000000000000000000000000000000009', '9222222222222222222222222222222222222222', 'completed', 'https://github.com/acme/stage-origin/pull/2', 'merged', 1769900400, 0, 0, 'cs-s-swept-only', 1769900000, 1769900500);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-s-1-review-1', 'cs-s-1', 'acme/stage-origin', 'chg-s-clean'),"
    "('run-s-1-review-1', 'cs-s-1', 'acme/stage-origin', 'chg-s-dirty'),"
    "('run-s-2', 'cs-s-swept-only', 'acme/stage-origin', 'chg-s-swept');"
    "INSERT INTO step_results (id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, carried_from) VALUES "
    "('sr-s-1-rev', 'run-s-1', 'review', 1, 'passed', 0, 20000, NULL, NULL),"
    "('sr-s-2-rev', 'run-s-2', 'review', 1, 'passed', 0, 10000, NULL, NULL);");
  insert_step_round_with_blobs(db,
    "rnd-s-1-1", "sr-s-1-rev", 1, "initial",
    "{\"findings\":[{\"action\":\"fix\",\"severity\":\"error\"}]}",
    NULL, NULL, NULL, 10000, 1769827300);
  insert_step_round_with_blobs(db,
    "rnd-s-1-2", "sr-s-1-rev", 2, "auto_fix",
    NULL, NULL, NULL, "fixed verify mismatch", 10000, 1769827500);
  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-s-1', 'acme/stage-origin', 'missing-exhaustiveness', 'file:src/verify.rs', '[\"chg-s-dirty\"]', '[\"run-s-1-verify-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Stage-suffixed verify finding attributed strictly to chg-s-dirty\"}]', 'ck-s-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/verify.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\",\"landed_commit\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"}', "
    "1, 1769827400, 1769827800),"
    "('def-s-2', 'acme/stage-origin', 'unvalidated-boundary-input', 'file:src/swept.rs', '[\"chg-s-swept\"]', '[\"run-s-2\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Swept change defect with detached active_changeset_id\"}]', 'ck-s-2', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/swept.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\",\"landed_commit\":\"cccccccccccccccccccccccccccccccccccccccc\"}', "
    "1, 1769900100, 1769900400);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-s-1', 'chg-s-dirty'),"
    "('def-s-2', 'chg-s-swept');");
  exec_sql(db,
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-s-1', 'acme/stage-origin', 'missing-exhaustiveness', 'file:src/verify.rs', "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/verify.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\",\"landed_commit\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"}', "
    "1769827800, 1769827800),"
    "('def-s-2', 'acme/stage-origin', 'unvalidated-boundary-input', 'file:src/swept.rs', "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/swept.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\",\"landed_commit\":\"cccccccccccccccccccccccccccccccccccccccc\"}', "
    "1769900400, 1769900400);");
  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('acme/stage-origin', 'missing-exhaustiveness', 'file:src/verify.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/verify.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\",\"landed_commit\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"}', "
    "'[[\"chg-s-dirty\"]]', NULL, 3, 1, NULL, 1769827800),"
    "('acme/stage-origin', 'unvalidated-boundary-input', 'file:src/swept.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"acme/stage-origin\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/swept.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\",\"landed_commit\":\"cccccccccccccccccccccccccccccccccccccccc\"}', "
    "'[[\"chg-s-swept\"]]', NULL, 3, 1, NULL, 1769900400);");
  sqlite3_close(db);
}

static void build_hash_repo_ids_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_hash_repo_ids.sqlite3", 1);
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('1111aaaa2222', '/tmp/fixture-hash-https', 'https://github.com/acme/hash-https.git', 'main', 1769800000),"
    "('3333bbbb4444', '/tmp/fixture-hash-ssh', 'git@github.com:acme/hash-ssh.git', 'main', 1769800000),"
    "('5555cccc6666', '/tmp/fixture-merged-1', 'https://github.com/acme/merged-hashes.git', 'main', 1769800000),"
    "('7777dddd8888', '/tmp/fixture-merged-2', 'git@github.com:acme/merged-hashes.git', 'main', 1769800000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-hh-1', '1111aaaa2222', 'feat/hh-1', 'main', 'single-implicit', 'https://github.com/acme/hash-https/pull/1', 1769900000, 1769900200),"
    "('cs-hs-1', '3333bbbb4444', 'feat/hs-1', 'main', 'single-implicit', 'https://github.com/acme/hash-ssh/pull/1', 1769901000, 1769901200),"
    "('cs-mh-1', '5555cccc6666', 'feat/mh-1', 'main', 'single-implicit', 'https://github.com/acme/merged-hashes/pull/1', 1769902000, 1769902200),"
    "('cs-mh-2', '7777dddd8888', 'feat/mh-2', 'main', 'single-implicit', 'https://github.com/acme/merged-hashes/pull/2', 1769903000, 1769903200);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-hh-1', '1111aaaa2222', 'Canonicalize HTTPS repo hash id', '[\"alice\"]', 'cs-hh-1', 0, 1769900000, 1769900200),"
    "('chg-hs-1', '3333bbbb4444', 'Canonicalize SSH repo hash id', '[\"bob\"]', 'cs-hs-1', 0, 1769901000, 1769901200),"
    "('chg-mh-1', '5555cccc6666', 'First legacy hash change for merged repo', '[\"alice\"]', 'cs-mh-1', 0, 1769902000, 1769902200),"
    "('chg-mh-2', '7777dddd8888', 'Second legacy hash change for merged repo', '[\"carol\"]', 'cs-mh-2', 0, 1769903000, 1769903200);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-hh-1', '1111aaaa2222', 'feat/hh-1', 'a100000000000000000000000000000000000001', '0000000000000000000000000000000000000001', 'a100000000000000000000000000000000000001', 'completed', 'https://github.com/acme/hash-https/pull/1', 'merged', 1769900150, 0, 0, 'cs-hh-1', 1769900000, 1769900200),"
    "('run-hs-1', '3333bbbb4444', 'feat/hs-1', 'a200000000000000000000000000000000000002', '0000000000000000000000000000000000000002', 'a200000000000000000000000000000000000002', 'completed', 'https://github.com/acme/hash-ssh/pull/1', 'merged', 1769901150, 0, 0, 'cs-hs-1', 1769901000, 1769901200),"
    "('run-mh-1', '5555cccc6666', 'feat/mh-1', 'a300000000000000000000000000000000000003', '0000000000000000000000000000000000000003', 'a300000000000000000000000000000000000003', 'completed', 'https://github.com/acme/merged-hashes/pull/1', 'merged', 1769902150, 0, 0, 'cs-mh-1', 1769902000, 1769902200),"
    "('run-mh-2', '7777dddd8888', 'feat/mh-2', 'a400000000000000000000000000000000000004', '0000000000000000000000000000000000000004', 'a400000000000000000000000000000000000004', 'completed', 'https://github.com/acme/merged-hashes/pull/2', 'merged', 1769903150, 0, 0, 'cs-mh-2', 1769903000, 1769903200);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-hh-1', 'cs-hh-1', '1111aaaa2222', 'chg-hh-1'),"
    "('run-hs-1', 'cs-hs-1', '3333bbbb4444', 'chg-hs-1'),"
    "('run-mh-1', 'cs-mh-1', '5555cccc6666', 'chg-mh-1'),"
    "('run-mh-2', 'cs-mh-2', '7777dddd8888', 'chg-mh-2');"
    "INSERT INTO step_results (id, run_id, step_name, step_order, status, exit_code, duration_ms, findings_json, carried_from) VALUES "
    "('sr-hh-1', 'run-hh-1', 'review', 1, 'passed', 0, 10000, NULL, NULL),"
    "('sr-hs-1', 'run-hs-1', 'review', 1, 'passed', 0, 12000, NULL, NULL),"
    "('sr-mh-1', 'run-mh-1', 'review', 1, 'passed', 0, 14000, NULL, NULL),"
    "('sr-mh-2', 'run-mh-2', 'review', 1, 'passed', 0, 16000, NULL, NULL);");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-hh-1', '1111aaaa2222', 'unvalidated-boundary-input', 'file:src/https.rs', '[\"chg-hh-1\"]', '[\"run-hh-1\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Boundary parser under HTTPS 12-hex repo id\"}]', 'ck-hh-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"1111aaaa2222\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/https.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769900050, 1769900150),"
    "('def-hs-1', '3333bbbb4444', 'missing-exhaustiveness', 'file:src/ssh.rs', '[\"chg-hs-1\"]', '[\"run-hs-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Missing match arm under SSH 12-hex repo id\"}]', 'ck-hs-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"3333bbbb4444\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/ssh.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', "
    "1, 1769901050, 1769901150),"
    "('def-mh-1', '5555cccc6666', 'missing-exhaustiveness', 'file:src/shared.rs', '[\"chg-mh-1\"]', '[\"run-mh-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"First occurrence under first legacy hash id\"}]', 'ck-mh-1', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"5555cccc6666\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "1, 1769902050, 1769902150),"
    "('def-mh-2', '7777dddd8888', 'missing-exhaustiveness', 'file:src/shared.rs', '[\"chg-mh-2\"]', '[\"run-mh-2\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Second occurrence under second legacy hash id\"}]', 'ck-mh-2', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"7777dddd8888\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', "
    "1, 1769903050, 1769903150),"
    "('def-mh-3', '7777dddd8888', 'unvalidated-boundary-input', 'file:src/second.rs', '[\"chg-mh-2\"]', '[\"run-mh-2\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Disjoint defect under second legacy hash id\"}]', 'ck-mh-3', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"7777dddd8888\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/second.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "1, 1769903060, 1769903160);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-hh-1', 'chg-hh-1'),('def-hs-1', 'chg-hs-1'),('def-mh-1', 'chg-mh-1'),('def-mh-2', 'chg-mh-2'),('def-mh-3', 'chg-mh-2');");

  exec_sql(db,
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-hh-1', '1111aaaa2222', 'unvalidated-boundary-input', 'file:src/https.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"1111aaaa2222\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/https.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', 1769900150, 1769900150),"
    "('def-hs-1', '3333bbbb4444', 'missing-exhaustiveness', 'file:src/ssh.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"3333bbbb4444\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/ssh.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', 1769901150, 1769901150),"
    "('def-mh-1', '5555cccc6666', 'missing-exhaustiveness', 'file:src/shared.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"5555cccc6666\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', 1769902150, 1769902150),"
    "('def-mh-2', '7777dddd8888', 'missing-exhaustiveness', 'file:src/shared.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"7777dddd8888\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', 1769903150, 1769903150),"
    "('def-mh-3', '7777dddd8888', 'unvalidated-boundary-input', 'file:src/second.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"7777dddd8888\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/second.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', 1769903160, 1769903160);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('1111aaaa2222', 'unvalidated-boundary-input', 'file:src/https.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"1111aaaa2222\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/https.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', '[[\"chg-hh-1\"]]', NULL, 3, 1, NULL, 1769900150),"
    "('3333bbbb4444', 'missing-exhaustiveness', 'file:src/ssh.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"3333bbbb4444\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/ssh.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', '[[\"chg-hs-1\"]]', NULL, 3, 1, NULL, 1769901150),"
    "('5555cccc6666', 'missing-exhaustiveness', 'file:src/shared.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"5555cccc6666\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', '[[\"chg-mh-1\"]]', "
    "'{\"acknowledged_count\":1,\"acknowledged_by\":\"owner-1\",\"rationale\":\"Owner reviewed initial deferral before second hash merge\"}', 3, 0, NULL, 1769902150),"
    "('7777dddd8888', 'missing-exhaustiveness', 'file:src/shared.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"7777dddd8888\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/shared.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', '[[\"chg-mh-2\"]]', NULL, 3, 0, NULL, 1769903150),"
    "('7777dddd8888', 'unvalidated-boundary-input', 'file:src/second.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"7777dddd8888\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/second.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', '[[\"chg-mh-2\"]]', NULL, 3, 1, NULL, 1769903160);"
    "INSERT INTO domain_churn_watermarks "
    "(repo_id, defect_class, defect_scope, acknowledged_count, acknowledged_by, rationale, updated_at) VALUES "
    "('5555cccc6666', 'missing-exhaustiveness', 'file:src/shared.rs', 1, 'owner-1', 'Owner reviewed initial deferral before second hash merge', 1769902150);"
    "INSERT INTO domain_gate_escapes "
    "(id, repo_id, changeset_id, defect_class, defect_scope, description, recorded_at) VALUES "
    "('esc-mh-1', '7777dddd8888', 'cs-mh-2', 'unvalidated-boundary-input', 'file:src/second.rs', 'Post-merge edge case under second legacy hash id', 1769904000);"
    "INSERT INTO domain_gate_escape_changes (escape_id, change_id) VALUES ('esc-mh-1', 'chg-mh-2');");

  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);
}

static void build_hash_sm1_merge_invariants_db(const char *dir) {
  sqlite3 *db = open_fresh_db(dir, "v1_hash_sm1_merge_invariants.sqlite3", 1);
  init_full_schema(db);
  exec_sql(db,
    "INSERT INTO repos (id, working_path, upstream_url, default_branch, created_at) VALUES "
    "('aaaa1111bbbb', '/tmp/fixture-sm1-m1', 'https://github.com/acme/sm1-merge.git', 'main', 1769900000),"
    "('cccc2222dddd', '/tmp/fixture-sm1-m2', 'git@github.com:acme/sm1-merge.git', 'main', 1769900000),"
    "('eeee3333ffff', '/tmp/fixture-sm1-badscp', '-evilhost:acme/evil.git', 'main', 1769900000);"
    "INSERT INTO domain_changesets (id, repo_id, branch, default_branch, mode, pull_request, created_at, updated_at) VALUES "
    "('cs-sm-1', 'aaaa1111bbbb', 'feat/sm-1', 'main', 'single-implicit', 'https://github.com/acme/sm1-merge/pull/1', 1769901000, 1769901100),"
    "('cs-sm-2', 'cccc2222dddd', 'feat/sm-2', 'main', 'single-implicit', NULL, 1769902000, 1769902100),"
    "('cs-sm-3', 'eeee3333ffff', 'feat/bad-scp', 'main', 'single-implicit', 'https://github.com/acme/evil/pull/1', 1769903000, 1769903100);"
    "INSERT INTO domain_changes (id, repo_id, intent, authors_and_fixers_json, active_changeset_id, bundle_order, created_at, updated_at) VALUES "
    "('chg-sm-1', 'aaaa1111bbbb', 'First legacy hash change for SM1 merge invariants', '[\"alice\"]', 'cs-sm-1', 0, 1769901000, 1769901100),"
    "('chg-sm-2', 'cccc2222dddd', 'Second legacy hash change for SM1 merge invariants', '[\"bob\"]', 'cs-sm-2', 0, 1769902000, 1769902100),"
    "('chg-sm-3', 'eeee3333ffff', 'Malformed SCP host stays raw repo id', '[\"carol\"]', 'cs-sm-3', 0, 1769903000, 1769903100);"
    "INSERT INTO runs (id, repo_id, branch, head_sha, base_sha, submitted_head_sha, status, pr_url, pr_state, ci_ready_at, parked_ms, local_only, changeset_id, created_at, updated_at) VALUES "
    "('run-sm-1', 'aaaa1111bbbb', 'feat/sm-1', 'b100000000000000000000000000000000000001', '0000000000000000000000000000000000000001', 'b100000000000000000000000000000000000001', 'completed', 'https://github.com/acme/sm1-merge/pull/1', 'merged', 1769901050, 0, 0, 'cs-sm-1', 1769901000, 1769901100),"
    "('run-sm-2', 'cccc2222dddd', 'feat/sm-2', 'b200000000000000000000000000000000000002', '0000000000000000000000000000000000000002', 'b200000000000000000000000000000000000002', 'failed', NULL, NULL, NULL, 0, 1, 'cs-sm-2', 1769902000, 1769902100),"
    "('run-sm-3', 'eeee3333ffff', 'feat/bad-scp', 'b300000000000000000000000000000000000003', '0000000000000000000000000000000000000003', 'b300000000000000000000000000000000000003', 'completed', 'https://github.com/acme/evil/pull/1', 'merged', 1769903050, 0, 0, 'cs-sm-3', 1769903000, 1769903100);"
    "INSERT INTO domain_run_swept_changes (run_id, changeset_id, repo_id, change_id) VALUES "
    "('run-sm-1', 'cs-sm-1', 'aaaa1111bbbb', 'chg-sm-1'),"
    "('run-sm-2', 'cs-sm-2', 'cccc2222dddd', 'chg-sm-2'),"
    "('run-sm-3', 'cs-sm-3', 'eeee3333ffff', 'chg-sm-3');");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-sm-1a', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/elim_recur.rs', '[\"chg-sm-1\"]', '[\"run-sm-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Eliminated under first hash\"}]', 'ck-sm-1a', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/elim_recur.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769901010, 1769901050),"
    "('def-sm-5a', 'aaaa1111bbbb', 'unvalidated-boundary-input', 'file:src/elim_unsettled.rs', '[\"chg-sm-1\"]', '[\"run-sm-1\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Eliminated before unmatched unsettled recurrence\"}]', 'ck-sm-5a', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/elim_unsettled.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', "
    "1, 1769901020, 1769901060),"
    "('def-sm-5b', 'cccc2222dddd', 'unvalidated-boundary-input', 'file:src/elim_unsettled.rs', '[\"chg-sm-2\"]', '[\"run-sm-2\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Unmatched unsettled recurrence under second hash\"}]', 'ck-sm-5b', 0, NULL, NULL, 0, 1769902020, 1769902060);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-sm-1a', 'chg-sm-1'),('def-sm-5a', 'chg-sm-1'),('def-sm-5b', 'chg-sm-2');"
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-sm-1a', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/elim_recur.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/elim_recur.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', 1769901050, 1769901050),"
    "('def-sm-5a', 'aaaa1111bbbb', 'unvalidated-boundary-input', 'file:src/elim_unsettled.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/elim_unsettled.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', 1769901060, 1769901060);");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-sm-6a', 'cccc2222dddd', 'missing-exhaustiveness', 'file:src/pre_elim_single.rs', '[\"chg-sm-2\"]', '[\"run-sm-2\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Older unsettled defect already covered by later elimination\"}]', 'ck-sm-6a', 0, NULL, NULL, 0, 1769900400, 1769900500),"
    "('def-sm-6b', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_single.rs', '[\"chg-sm-1\"]', '[\"run-sm-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Later upstream elimination covering earlier unsettled defect\"}]', 'ck-sm-6b', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_single.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', "
    "1, 1769902400, 1769902500),"
    "('def-sm-7a', 'cccc2222dddd', 'missing-exhaustiveness', 'file:src/pre_elim_multi.rs', '[\"chg-sm-2\"]', '[\"run-sm-2\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Older multi-hash repair defect preceding later elimination\"}]', 'ck-sm-7a', 1, NULL, NULL, 0, 1769900400, 1769900500),"
    "('def-sm-7b', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_multi.rs', '[\"chg-sm-1\"]', '[\"run-sm-1\"]', "
    "'[{\"stage\":\"code\",\"summary\":\"Later multi-hash upstream elimination\"}]', 'ck-sm-7b', 0, "
    "'{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_multi.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', "
    "1, 1769902400, 1769902500);");

  exec_sql(db,
    "INSERT INTO domain_change_defects "
    "(id, repo_id, defect_class, defect_scope, attributed_changes_json, origin_run_ids_json, root_causes_json, content_key, repair_introduced, instance_closure_json, systemic_closure_json, settled, created_at, updated_at) VALUES "
    "('def-sm-8a', 'cccc2222dddd', 'unvalidated-boundary-input', 'file:src/pre_elim_unseen.rs', '[\"chg-sm-2\"]', '[\"run-sm-2\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Older unseen unsettled defect predating upstream elimination\"}]', 'ck-sm-8a', 0, NULL, NULL, 0, 1769900400, 1769900500),"
    "('def-sm-9b', 'cccc2222dddd', 'unvalidated-boundary-input', 'file:src/post_elim_repair.rs', '[\"chg-sm-2\"]', '[\"run-sm-2\"]', "
    "'[{\"stage\":\"design\",\"summary\":\"Post-elimination repair-introduced unsettled defect on covered change\"}]', 'ck-sm-9b', 1, NULL, NULL, 0, 1769902400, 1769902500);"
    "INSERT INTO domain_change_defect_attributions (defect_id, change_id) VALUES "
    "('def-sm-6a', 'chg-sm-2'),('def-sm-6b', 'chg-sm-1'),('def-sm-7a', 'chg-sm-2'),('def-sm-7b', 'chg-sm-1'),('def-sm-8a', 'chg-sm-2'),('def-sm-9b', 'chg-sm-2');"
    "INSERT INTO domain_two_part_closures "
    "(defect_id, repo_id, defect_class, defect_scope, instance_closure_json, systemic_closure_json, created_at, updated_at) VALUES "
    "('def-sm-6b', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_single.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_single.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', 1769902500, 1769902500),"
    "('def-sm-7b', 'aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_multi.rs', '{\"kind\":\"fixed-before-landing\"}', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_multi.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', 1769902500, 1769902500);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_single.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_single.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-2\"],[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769902500),"
    "('cccc2222dddd', 'missing-exhaustiveness', 'file:src/pre_elim_multi.rs', 'defect-detected', NULL, '[[\"chg-sm-2\"]]', NULL, 3, 0, NULL, 1769900500),"
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/pre_elim_multi.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/pre_elim_multi.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769902500),"
    "('aaaa1111bbbb', 'unvalidated-boundary-input', 'file:src/pre_elim_unseen.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/pre_elim_unseen.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769902500),"
    "('aaaa1111bbbb', 'unvalidated-boundary-input', 'file:src/post_elim_repair.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/post_elim_repair.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-2\"],[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769901000);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/elim_recur.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/elim_recur.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-1\"]]', NULL, 2, 1, NULL, 1769901000),"
    "('cccc2222dddd', 'missing-exhaustiveness', 'file:src/elim_recur.rs', 'defect-detected', NULL, '[[\"chg-sm-2\"]]', NULL, 5, 0, NULL, 1769902000),"
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/elim_defer.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/elim_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"unrepresentable-type\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769901000),"
    "('cccc2222dddd', 'missing-exhaustiveness', 'file:src/elim_defer.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"cccc2222dddd\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/elim_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', '[[\"chg-sm-2\"]]', NULL, 3, 0, NULL, 1769902000),"
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/falsified_vs_defer.rs', 'elimination-falsified', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/falsified_vs_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"deterministic-check\"],\"elimination_state\":\"falsified\"}', '[[\"chg-sm-1\"]]', NULL, 3, 0, NULL, 1769901000),"
    "('cccc2222dddd', 'missing-exhaustiveness', 'file:src/falsified_vs_defer.rs', 'deferred-expired', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"cccc2222dddd\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/falsified_vs_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"expired\"}', '[[\"chg-sm-2\"]]', NULL, 3, 0, NULL, 1769902000);");

  exec_sql(db,
    "INSERT INTO domain_standing_closures "
    "(repo_id, defect_class, defect_scope, state, closure_json, seen_occurrences_json, watermark_json, churn_threshold, clean_verifications, last_reopen_rationale, updated_at) VALUES "
    "('aaaa1111bbbb', 'vacuous-assertion', 'file:src/reopened_vs_defer.rs', 'reopened-by-owner', "
    "'{\"kind\":\"owner-accepted-risk\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"file:src/reopened_vs_defer.rs\",\"owner_actor\":\"owner-1\",\"owner_kind\":\"authorized-owner-agent\",\"owner_origin\":\"interactive_cli\",\"rationale\":\"Owner accepted prior risk before reopening\",\"acceptance_state\":\"reopened\"}', '[[\"chg-sm-1\"]]', NULL, 3, 0, 'Owner reopened risk for upstream elimination', 1769901000),"
    "('cccc2222dddd', 'vacuous-assertion', 'file:src/reopened_vs_defer.rs', 'deferred-expired', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"cccc2222dddd\",\"defect_class\":\"vacuous-assertion\",\"defect_scope\":\"file:src/reopened_vs_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"expired\"}', '[[\"chg-sm-2\"]]', NULL, 3, 0, NULL, 1769902000),"
    "('aaaa1111bbbb', 'unvalidated-boundary-input', 'file:src/elim_unsettled.rs', 'eliminated-upstream', "
    "'{\"kind\":\"eliminated-upstream\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"unvalidated-boundary-input\",\"defect_scope\":\"file:src/elim_unsettled.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"elimination_forms\":[\"fail-closed-edge\"],\"elimination_state\":\"valid\"}', '[[\"chg-sm-1\"]]', NULL, 3, 1, NULL, 1769901000),"
    "('aaaa1111bbbb', 'missing-exhaustiveness', 'file:src/reverse_order_defer.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"aaaa1111bbbb\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/reverse_order_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', '[[\"chg-sm-1\"]]', NULL, 3, 0, NULL, 1769903000),"
    "('cccc2222dddd', 'missing-exhaustiveness', 'file:src/reverse_order_defer.rs', 'deferred-active', "
    "'{\"kind\":\"deferred-within-bounds\",\"repo\":\"cccc2222dddd\",\"defect_class\":\"missing-exhaustiveness\",\"defect_scope\":\"file:src/reverse_order_defer.rs\",\"certifier_actor\":\"checker-1\",\"certifier_kind\":\"independent-checker\",\"certifier_origin\":\"interactive\",\"deferral_bounds\":[\"proportionality\"],\"deferral_state\":\"active\"}', '[[\"chg-sm-2\"]]', NULL, 3, 0, NULL, 1769901000);");

  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  sqlite3_close(db);
}

static int add_uncheckpointed_wal_marker(const char *db_path) {
  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(db_path, &db, SQLITE_OPEN_READWRITE, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, "open add_wal_marker", rc);
  }
  exec_sql(db, "PRAGMA journal_mode = WAL;");
  exec_sql(db, "PRAGMA wal_checkpoint(TRUNCATE);");
  int persist = 1;
  rc = sqlite3_file_control(db, "main", SQLITE_FCNTL_PERSIST_WAL, &persist);
  if (rc != SQLITE_OK) {
    die_sql(db, "persist wal add_wal_marker", rc);
  }
  exec_sql(db, "PRAGMA wal_autocheckpoint = 0;");
  exec_sql(db,
    "INSERT OR REPLACE INTO migrated_v1_receipts (source_fingerprint, migrated_at_ms, repo_count, counts_json) "
    "VALUES ('pre-existing-real-wal-marker', 1769999999000, 0, '{}');");
  sqlite3_close(db);
  return 0;
}

static int check_wal_marker(const char *db_path) {
  sqlite3 *db = NULL;
  int rc = sqlite3_open_v2(db_path, &db, SQLITE_OPEN_READWRITE, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, "open check_wal_marker", rc);
  }
  sqlite3_stmt *stmt = NULL;
  rc = sqlite3_prepare_v2(
      db,
      "SELECT COUNT(*) FROM migrated_v1_receipts WHERE source_fingerprint = 'pre-existing-real-wal-marker';",
      -1, &stmt, NULL);
  if (rc != SQLITE_OK) {
    die_sql(db, "prepare check_wal_marker", rc);
  }
  int found = 0;
  if (sqlite3_step(stmt) == SQLITE_ROW) {
    found = sqlite3_column_int(stmt, 0);
  }
  sqlite3_finalize(stmt);
  sqlite3_close(db);
  return found == 1 ? 0 : 1;
}

int main(int argc, char **argv) {
  if (argc == 3 && strcmp(argv[1], "--add-wal-marker") == 0) {
    return add_uncheckpointed_wal_marker(argv[2]);
  }
  if (argc == 3 && strcmp(argv[1], "--check-wal-marker") == 0) {
    return check_wal_marker(argv[2]);
  }
  if (argc != 2 || !argv[1] || argv[1][0] == '\0') {
    fprintf(stderr, "usage: mk_v1_fixtures <out-dir> | --add-wal-marker <db> | --check-wal-marker <db>\n");
    return 2;
  }
  const char *out_dir = argv[1];
  build_valid_db(out_dir);
  build_wal_uncheckpointed_db(out_dir);
  build_empty_db(out_dir);
  build_missing_table_db(out_dir);
  build_corrupt_sm1_state_db(out_dir);
  build_corrupt_prose_reminder_db(out_dir);
  build_corrupt_self_certified_db(out_dir);
  build_corrupt_deferred_2occ_db(out_dir);
  build_corrupt_attr_mismatch_db(out_dir);
  build_corrupt_unpassed_escape_db(out_dir);
  build_legacy_scopes_db(out_dir);
  build_corrupt_unsafe_scope_dbs(out_dir);
  build_corrupt_unscoped_unclassified_db(out_dir);
  build_corrupt_older_cs_mode_db(out_dir);
  build_corrupt_sm1_substate_db(out_dir);
  build_corrupt_sm1_contradict_elim_db(out_dir);
  build_corrupt_sm1_contradict_def_db(out_dir);
  build_corrupt_untrimmed_repo_db(out_dir);
  build_corrupt_untrimmed_cs_db(out_dir);
  build_corrupt_untrimmed_esc_db(out_dir);
  build_fv_stage_origin_db(out_dir);
  build_hash_repo_ids_db(out_dir);
  build_hash_sm1_merge_invariants_db(out_dir);
  return 0;
}
