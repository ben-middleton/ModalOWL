//! Line-oriented normalized input shared by the OWL front end and native CLI.
//! Each def appends one expression, with backward references to earlier IDs.
//! A batch uses either individual "query L R" lines or one "classify ID ...".
//! The latter returns one row per ID, listing only entailed IDs from that list.
//! A single '*' in a row means that this subclass is unsatisfiable.
use super::*;
use std::collections::BTreeMap;
use std::io::{BufRead, Write};

fn number(s: &str) -> Result<usize, String> {
    s.parse().map_err(|_| format!("expected a number, got {s}"))
}
fn numbers(ss: &[&str]) -> Result<Vec<Id>, String> {
    ss.iter().map(|s| number(s)).collect()
}
fn range(mask: &str, value: &str) -> Result<Range, String> {
    let types = mask.parse::<u32>().map_err(|_| "invalid datatype mask")?;
    let literal = if value == "-" {
        None
    } else {
        Some(number(value)?)
    };
    Ok(Range { types, literal })
}

fn line(o: &mut Ontology, w: &[&str], queries: &mut Vec<(Id, Id)>) -> Result<(), String> {
    let c = |s: &str| {
        number(s).and_then(|id| {
            if id < o.concepts.len() {
                Ok(id)
            } else {
                Err(format!("undefined concept {id}"))
            }
        })
    };
    let d = |s: &str| {
        number(s).and_then(|id| {
            if id == UNIVERSAL {
                Err("top data property is allowed only as a superproperty".into())
            } else {
                Ok(id)
            }
        })
    };
    match w {
        [] => {}
        ["def", args @ ..] => {
            let expr = match *args {
                ["atom"] => Concept::Atom,
                ["nom"] => Concept::Nominal,
                ["and", ref ids @ ..] if ids.len() >= 2 => {
                    Concept::And(ids.iter().map(|s| c(s)).collect::<Result<_, _>>()?)
                }
                ["some", r, b] => Concept::Some(number(r)?, c(b)?),
                ["self", r] => Concept::HasSelf(number(r)?),
                ["data", r, m, v] => Concept::Data(d(r)?, range(m, v)?),
                ["possible", b] => Concept::Possible(c(b)?),
                _ => return Err("invalid expression definition".into()),
            };
            o.add(expr);
        }
        ["sub", a, b] => {
            o.inclusions.insert((c(a)?, c(b)?));
        }
        ["chain", sup, rs @ ..] => o.chains.push((numbers(rs)?, number(sup)?)),
        ["range", r, b] => o.ranges.push((number(r)?, c(b)?)),
        ["dsub", a, b] => {
            let a = d(a)?;
            let b = number(b)?;
            if b != UNIVERSAL {
                o.data_inclusions.push((a, b));
            }
        }
        ["drange", r, m, v] => o.data_ranges.push((d(r)?, range(m, v)?)),
        ["functional", r] => {
            o.functional.insert(d(r)?);
        }
        ["key", b, rs @ ..] => {
            let sep = rs
                .iter()
                .position(|&s| s == "/")
                .ok_or("expected / in key")?;
            o.keys.push(Key {
                class: c(b)?,
                objects: numbers(&rs[..sep])?,
                data: rs[sep + 1..]
                    .iter()
                    .map(|s| d(s))
                    .collect::<Result<_, _>>()?,
            });
        }
        ["query", a, b] => queries.push((c(a)?, c(b)?)),
        _ => return Err("unknown or malformed statement".into()),
    }
    Ok(())
}

pub fn run(input: impl BufRead, mut output: impl Write) -> Result<(), String> {
    let mut o = Ontology::default();
    let mut queries = Vec::new();
    let mut terms = None;
    for (i, row) in input.lines().enumerate() {
        let row = row.map_err(|e| e.to_string())?;
        let w: Vec<_> = row.split_whitespace().collect();
        if let ["classify", ids @ ..] = w.as_slice() {
            if ids.is_empty() || terms.is_some() || !queries.is_empty() {
                return Err(format!(
                    "line {}: expected a single nonempty classification batch",
                    i + 1
                ));
            }
            let ids = numbers(ids).map_err(|e| format!("line {}: {e}", i + 1))?;
            if let Some(id) = ids.iter().find(|&&id| id >= o.concepts.len()) {
                return Err(format!("line {}: undefined concept {id}", i + 1));
            }
            terms = Some(ids);
        } else if terms.is_some() && !w.is_empty() {
            return Err(format!(
                "line {}: unexpected statement after classify",
                i + 1
            ));
        } else {
            line(&mut o, &w, &mut queries).map_err(|e| format!("line {}: {e}", i + 1))?;
        }
    }
    let mut classifier = Classifier::new(&o);
    let mut output = std::io::BufWriter::new(&mut output);
    if let Some(ids) = terms {
        let mut requested = vec![false; o.concepts.len()];
        for &id in &ids {
            requested[id] = true;
        }
        for id in ids {
            if let Some(supers) = classifier.try_superclasses(id) {
                for c in supers {
                    if requested[c] {
                        write!(output, "{c} ").map_err(|e| e.to_string())?;
                    }
                }
                writeln!(output).map_err(|e| e.to_string())?;
            } else {
                writeln!(output, "*").map_err(|e| e.to_string())?;
            }
        }
    } else {
        let mut answers = vec![false; queries.len()];
        let mut groups: BTreeMap<Id, Vec<(usize, Id)>> = BTreeMap::new();
        for (i, (a, b)) in queries.into_iter().enumerate() {
            groups.entry(a).or_default().push((i, b));
        }
        for (a, group) in groups {
            let supers = classifier.try_superclasses(a);
            for (i, b) in group {
                answers[i] = supers.as_ref().is_none_or(|set| set.contains(&b));
            }
        }
        for answer in answers {
            writeln!(output, "{answer}").map_err(|e| e.to_string())?;
        }
    }
    output.flush().map_err(|e| e.to_string())
}
