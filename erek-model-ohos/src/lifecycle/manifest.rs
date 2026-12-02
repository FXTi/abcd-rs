//! Iterative JSON5-tolerant `module.json` / `module.json5` / `config.json`
//! entry-path extraction (`0` recursion).

use std::collections::BTreeSet;

fn clean_manifest_entry_path(raw: &str) -> Option<String> {
    if raw.starts_with("$profile:") {
        return None;
    }
    let clean = raw
        .trim()
        .trim_start_matches("./")
        .trim_start_matches('/')
        .trim_end_matches(".ets")
        .trim_end_matches(".ts")
        .trim_end_matches(".js");
    (!clean.is_empty()).then(|| clean.to_owned())
}

fn insert_manifest_entry(entries: &mut BTreeSet<String>, raw: &str) {
    if let Some(clean) = clean_manifest_entry_path(raw) {
        if let Some(stripped) = clean.strip_prefix("src/main/")
            && !stripped.is_empty()
        {
            entries.insert(stripped.to_owned());
        }
        entries.insert(clean);
    }
}

/// Strip `//` line comments, `/* ... */` block comments, single-quoted strings,
/// unquoted identifier keys, and trailing commas before `}` or `]` from JSON5
/// text while preserving string literals verbatim (`0` recursion).
fn normalize_json5_to_json(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut no_comments = String::with_capacity(input.len() + 32);
    let mut i = 0usize;
    let mut quote: Option<u8> = None;
    while i < bytes.len() {
        if let Some(q) = quote {
            let ch = input[i..].chars().next().unwrap_or('\0');
            if ch == '\\' && i + 1 < bytes.len() {
                let esc = input[i + 1..].chars().next().unwrap_or('\0');
                if q == b'\'' && esc == '\'' {
                    no_comments.push('\'');
                } else {
                    no_comments.push('\\');
                    no_comments.push(esc);
                }
                i += 1 + esc.len_utf8();
                continue;
            }
            if ch as u32 == q as u32 {
                no_comments.push('"');
                quote = None;
                i += 1;
                continue;
            }
            if q == b'\'' && ch == '"' {
                no_comments.push('\\');
                no_comments.push('"');
                i += 1;
                continue;
            }
            no_comments.push(ch);
            i += ch.len_utf8();
            continue;
        }
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            quote = Some(bytes[i]);
            no_comments.push('"');
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    no_comments.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        let ch = input[i..].chars().next().unwrap_or('\0');
        no_comments.push(ch);
        i += ch.len_utf8();
    }

    let cbytes = no_comments.as_bytes();
    let mut out = String::with_capacity(no_comments.len() + 32);
    let mut j = 0usize;
    let mut in_s = false;
    let mut expect_key = false;
    while j < cbytes.len() {
        if in_s {
            let ch = no_comments[j..].chars().next().unwrap_or('\0');
            out.push(ch);
            j += ch.len_utf8();
            if ch == '\\' && j < cbytes.len() {
                let esc = no_comments[j..].chars().next().unwrap_or('\0');
                out.push(esc);
                j += esc.len_utf8();
            } else if ch == '"' {
                in_s = false;
            }
            continue;
        }
        if cbytes[j] == b'"' {
            in_s = true;
            expect_key = false;
            out.push('"');
            j += 1;
            continue;
        }
        if cbytes[j] == b'{' {
            expect_key = true;
            out.push('{');
            j += 1;
            continue;
        }
        if cbytes[j] == b'}' || cbytes[j] == b']' {
            expect_key = false;
            out.push(cbytes[j] as char);
            j += 1;
            continue;
        }
        if cbytes[j] == b',' {
            let mut k = j + 1;
            while k < cbytes.len() && cbytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < cbytes.len() && matches!(cbytes[k], b'}' | b']') {
                j += 1;
                continue;
            }
            expect_key = true;
            out.push(',');
            j += 1;
            continue;
        }
        if expect_key && (cbytes[j].is_ascii_alphabetic() || cbytes[j] == b'_' || cbytes[j] == b'$')
        {
            let start = j;
            while j < cbytes.len()
                && (cbytes[j].is_ascii_alphanumeric()
                    || cbytes[j] == b'_'
                    || cbytes[j] == b'$'
                    || cbytes[j] == b'-')
            {
                j += 1;
            }
            let mut k = j;
            while k < cbytes.len() && cbytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < cbytes.len() && cbytes[k] == b':' {
                out.push('"');
                out.push_str(&no_comments[start..j]);
                out.push('"');
                expect_key = false;
                continue;
            }
            out.push_str(&no_comments[start..j]);
            expect_key = false;
            continue;
        }
        if !cbytes[j].is_ascii_whitespace() {
            expect_key = false;
        }
        let ch = no_comments[j..].chars().next().unwrap_or('\0');
        out.push(ch);
        j += ch.len_utf8();
    }
    out
}

/// Extract `srcEntry` / `srcEntrance` / `srcPath` / `pages` / `routerMap` record hints from a
/// Stage-model `module.json` / `module.json5` or FA-model `config.json` payload
/// (iteratively, zero recursion).
#[must_use]
pub fn parse_manifest_src_entries(manifest_json: &str) -> BTreeSet<String> {
    let mut entries = BTreeSet::new();
    let normalized = normalize_json5_to_json(manifest_json);
    if let Ok(root) = serde_json::from_str::<serde_json::Value>(&normalized) {
        let mut stack: Vec<&serde_json::Value> = vec![&root];
        while let Some(val) = stack.pop() {
            match val {
                serde_json::Value::Object(map) => {
                    for (k, v) in map {
                        match k.as_str() {
                            "srcEntry" | "srcEntrance" | "srcPath" | "pageSourceFile" => {
                                if let Some(s) = v.as_str() {
                                    insert_manifest_entry(&mut entries, s);
                                }
                            }
                            "pages" | "routerMap" => match v {
                                serde_json::Value::Array(arr) => {
                                    for item in arr {
                                        if let Some(s) = item.as_str() {
                                            insert_manifest_entry(&mut entries, s);
                                        } else {
                                            stack.push(item);
                                        }
                                    }
                                }
                                serde_json::Value::String(s) => {
                                    insert_manifest_entry(&mut entries, s);
                                }
                                other => stack.push(other),
                            },
                            _ => stack.push(v),
                        }
                    }
                }
                serde_json::Value::Array(arr) => {
                    for item in arr {
                        stack.push(item);
                    }
                }
                _ => {}
            }
        }
    }

    // Fallback token scan for partial/unquoted manifest fragments.
    for key in [
        "\"srcEntry\"",
        "\"srcEntrance\"",
        "\"srcPath\"",
        "\"pageSourceFile\"",
    ] {
        let mut rest = normalized.as_str();
        while let Some(pos) = rest.find(key) {
            rest = &rest[pos + key.len()..];
            let trimmed = rest.trim_start();
            let Some(after_colon) = trimmed.strip_prefix(':') else {
                continue;
            };
            let after_colon = after_colon.trim_start();
            let Some(after_quote) = after_colon.strip_prefix('"') else {
                continue;
            };
            if let Some(end_q) = after_quote.find('"') {
                insert_manifest_entry(&mut entries, &after_quote[..end_q]);
                rest = &after_quote[end_q + 1..];
            }
        }
    }
    entries
}
