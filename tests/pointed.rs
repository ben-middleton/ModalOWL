use modalowl::{Concept::*, *};

fn run(program: &str) -> String {
    let mut output = Vec::new();
    protocol::run(program.as_bytes(), &mut output).unwrap();
    String::from_utf8(output).unwrap()
}

#[test]
fn actual_and_necessary_membership_in_one_batch() {
    // 2 = p, 3 = Person, 4 = Building, 5 = possible Building
    let laws = "def nom\ndef atom\ndef atom\ndef possible 4\ndef and 3 4\nsub 6 1\nsub 3 5\n";
    let queries =
        "consistent\ninstance 2 3\nquery 2 3\ninstance 2 4\ninstance 2 5\nquery 3 5\nquery 0 1\n";
    assert_eq!(
        run(&format!("{laws}actual 2 3\n{queries}")),
        "true\ntrue\nfalse\nfalse\ntrue\ntrue\nfalse\n"
    );
    assert_eq!(run(&format!("{laws}sub 2 3\nconsistent\n")), "false\n");
    assert_eq!(
        run(&format!("{laws}actual 2 3\ntypes 2\nconsistent\ntypes 2\n")),
        "0 2 3 5 \ntrue\n0 2 3 5 \n"
    );
    assert_eq!(
        run(&format!(
            "{laws}sub 2 3\ntypes 2\ninstance 2 4\nsatisfiable 0\n"
        )),
        "*\ntrue\nfalse\n"
    );
    assert_eq!(
        run(&format!("{laws}actual 2 3\nactual 2 4\nconsistent\n")),
        "false\n"
    );
    let rows = run(&format!("{laws}actual 2 3\nclassify 0 2 3 4 5 1\n"));
    assert_eq!(
        rows.lines().map(str::trim).collect::<Vec<_>>(),
        ["0", "0 2", "0 3 5", "0 4 5", "0 5", "*"]
    );
    for bad in [
        "actual 0 1",
        "instance 1 0",
        "actual 2 1",
        "consistent\nclassify 0",
    ] {
        assert!(protocol::run(bad.as_bytes(), Vec::new()).is_err(), "{bad}");
    }
}

#[test]
fn the_evaluation_world_and_a_larger_successor_are_distinct_tests() {
    let mut o = Ontology::default();
    let p = o.add(Nominal);
    let person = o.add(Atom);
    let other = o.add(Atom);
    let pp = o.add(And(vec![p, person]));
    let here = o.add(Some(UNIVERSAL, pp));
    let forbidden = o.add(And(vec![p, other]));
    o.actual.insert((p, person));
    o.inclusions.extend([(here, p), (forbidden, BOTTOM)]);
    let mut c = Classifier::new(&o);
    // Only p exists at the point, but a successor can add another object.
    assert!(c.is_consistent());
    assert!(!c.is_satisfiable(other));
    assert!(!c.superclasses(TOP).contains(&p));
    assert!(!c.superclasses(other).contains(&BOTTOM));
    assert!(!c.superclasses(p).contains(&person));
    assert!(c.is_instance(p, person));
    assert!(!c.is_instance(p, other));
}

#[test]
fn actual_facts_constrain_necessary_conclusions_through_named_proxies() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let p = o.add(Atom);
    let q = o.add(Atom);
    let possible_q = o.add(Possible(q));
    let forbidden = o.add(And(vec![p, possible_q]));
    let aq = o.add(And(vec![a, q]));
    let target = o.add(Atom);
    let witness = o.add(Some(2, aq));
    o.inclusions
        .extend([(forbidden, BOTTOM), (target, witness)]);
    assert!(!o.superclasses(target).contains(&BOTTOM));
    o.actual.insert((a, p));
    assert!(o.superclasses(target).contains(&BOTTOM));
    assert!(o.superclasses(aq).contains(&BOTTOM));
    // An unnamed Q at a successor is still possible.
    assert!(!o.superclasses(q).contains(&BOTTOM));
    compare_translation(&o);
}

#[test]
fn actual_equality_reaches_a_successor_and_returns_through_keys() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let c = o.add(Nominal);
    let p = o.add(Atom);
    let q = o.add(Atom);
    let pc = o.add(And(vec![p, c]));
    let at_c = o.add(Some(UNIVERSAL, pc));
    let possible = o.add(Possible(q));
    o.keys.push(Key {
        class: p,
        objects: vec![UNIVERSAL],
        data: vec![],
    });
    o.inclusions.extend([(q, p), (q, at_c)]);
    o.actual.extend([(a, b), (b, possible)]);
    let mut classifier = Classifier::new(&o);
    assert!(classifier.is_consistent());
    assert!(classifier.is_instance(a, possible));
    assert!(classifier.is_instance(a, c));
    assert!(classifier.superclasses(c).contains(&a));
    assert!(!classifier.superclasses(a).contains(&q));
    compare_translation(&o);
}

// An independent implementation of the Lean query translation. The native
// method seeds two trials directly and must agree on all input expressions.
fn compare_translation(o: &Ontology) {
    let mut translated = o.clone();
    let mut guard = vec![TOP];
    for (a, c) in std::mem::take(&mut translated.actual) {
        let at_a = translated.add(And(vec![a, c]));
        guard.push(translated.add(Some(UNIVERSAL, at_a)));
    }
    let guard = translated.add(And(guard));
    let marker = translated.add(Atom);
    let ids = 0..o.concepts.len();
    let probes: Vec<_> = ids
        .clone()
        .map(|i| {
            let marked = translated.add(And(vec![marker, i]));
            let exists = translated.add(Some(UNIVERSAL, marked));
            translated.add(Possible(exists))
        })
        .collect();
    let left: Vec<_> = ids
        .clone()
        .map(|i| translated.add(And(vec![guard, probes[i]])))
        .collect();
    let here: Vec<_> = ids
        .clone()
        .map(|i| translated.add(And(vec![guard, i])))
        .collect();
    let mut global = Classifier::new(&translated);
    let mut pointed = Classifier::new(o);
    assert_eq!(
        pointed.is_consistent(),
        !global.superclasses(guard).contains(&BOTTOM)
    );
    for i in ids.clone() {
        let necessary = global.superclasses(left[i]);
        let actual = global.superclasses(here[i]);
        let supers = pointed.superclasses(i);
        assert_eq!(
            pointed.is_satisfiable(i),
            !actual.contains(&BOTTOM),
            "satisfiable {i}"
        );
        for j in ids.clone() {
            assert_eq!(
                supers.contains(&j),
                necessary.contains(&probes[j]),
                "query {i} {j}"
            );
            if o.concepts[i] == Nominal {
                assert_eq!(
                    pointed.is_instance(i, j),
                    actual.contains(&j),
                    "instance {i} {j}"
                );
            }
        }
    }
}
