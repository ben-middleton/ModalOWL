use modalowl::{Concept::*, *};

#[test]
fn grouped_queries_and_sparse_classification_preserve_order() {
    let program =
        "def atom\ndef atom\ndef atom\ndef possible 2\ndef possible 3\nsub 2 3\nsub 4 5\n";
    let mut output = Vec::new();
    let queries = "query 4 6\nquery 5 3\nquery 4 5\nquery 1 3\nquery 4 6\n";
    protocol::run(format!("{program}{queries}").as_bytes(), &mut output).unwrap();
    assert_eq!(output, b"true\nfalse\ntrue\ntrue\ntrue\n");
    output.clear();
    protocol::run(
        format!("{program}classify 6 1 4 2 0\n").as_bytes(),
        &mut output,
    )
    .unwrap();
    let rows = String::from_utf8(output).unwrap();
    assert_eq!(
        rows.lines().map(str::trim).collect::<Vec<_>>(),
        ["0 6", "*", "0 4 6", "0 2 6", "0"]
    );
    assert!(protocol::run("classify 0 5".as_bytes(), Vec::new()).is_err());
}

#[test]
fn independent_classes_still_observe_global_clashes_and_universal_roles() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let c = o.add(Atom);
    let d = o.add(Atom);
    let pc = o.add(Possible(c));
    o.inclusions.insert((a, pc));
    let mut classifier = Classifier::new(&o);
    assert!(!classifier.superclasses(d).contains(&pc));
    assert!(classifier.superclasses(a).contains(&pc));
    o.inclusions.insert((c, BOTTOM));
    assert!(o.superclasses(d).contains(&BOTTOM));
    o.inclusions.remove(&(c, BOTTOM));
    let exists = o.add(Some(UNIVERSAL, pc));
    assert!(o.superclasses(d).contains(&exists));
}

#[test]
fn transitive_closure_joins_late_edges_and_propagates_conjunctions() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let b = o.add(Atom);
    let c = o.add(Atom);
    let d = o.add(Atom);
    let rb = o.add(Some(2, b));
    let rc = o.add(Some(2, c));
    let sd = o.add(Some(3, d));
    let rd = o.add(Some(2, d));
    let result = o.add(And(vec![rb, rc, rd]));
    o.inclusions.extend([(a, rb), (b, rc), (c, sd)]);
    o.chains.extend([(vec![2, 2], 2), (vec![3], 2)]);
    assert!(o.superclasses(a).contains(&result));
    assert!(!o.superclasses(b).contains(&result));
}

#[test]
fn composite_keys_require_all_shared_values() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let value = o.add(Nominal);
    let rv = o.add(Some(2, value));
    let seven = o.add(Data(
        2,
        Range {
            types: 1,
            literal: Option::Some(7),
        },
    ));
    let eight = o.add(Data(
        2,
        Range {
            types: 1,
            literal: Option::Some(8),
        },
    ));
    o.keys.push(Key {
        class: TOP,
        objects: vec![2],
        data: vec![2],
    });
    o.inclusions
        .extend([(a, rv), (b, rv), (a, seven), (b, eight)]);
    assert!(!o.superclasses(a).contains(&b));
    o.inclusions.insert((b, seven));
    assert!(o.superclasses(a).contains(&b));
}

#[test]
fn s4_without_collapsing_worlds_or_joining_separate_witnesses() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let b = o.add(Atom);
    let pa = o.add(Possible(a));
    let pb = o.add(Possible(b));
    let ppa = o.add(Possible(pa));
    let both = o.add(And(vec![pa, pb]));
    let ab = o.add(And(vec![a, b]));
    let pab = o.add(Possible(ab));
    o.inclusions.insert((ab, BOTTOM));
    assert!(o.superclasses(a).contains(&pa));
    assert!(o.superclasses(ppa).contains(&pa));
    assert!(!o.superclasses(pa).contains(&a));
    assert!(!o.superclasses(both).contains(&pab));
    assert!(o.superclasses(pab).contains(&BOTTOM));
}

#[test]
fn rigid_nominals_and_varying_domains() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let k = o.add(Atom);
    let pk = o.add(Possible(k));
    let pa = o.add(Possible(a));
    let ak = o.add(And(vec![a, k]));
    let exists = o.add(Some(UNIVERSAL, ak));
    o.inclusions.extend([(a, pk), (exists, a)]);
    assert!(o.superclasses(pa).contains(&a));
    assert!(!o.superclasses(TOP).contains(&a));
}

#[test]
fn successor_returns_a_fact_about_another_named_object() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let b = o.add(Nominal);
    let c = o.add(Atom);
    let h = o.add(Atom);
    let pc = o.add(Possible(c));
    let ph = o.add(Possible(h));
    let bh = o.add(And(vec![b, h]));
    let rbh = o.add(Some(2, bh));
    let bph = o.add(And(vec![b, ph]));
    let observed = o.add(Some(UNIVERSAL, bph));
    o.inclusions.extend([(a, pc), (c, rbh)]);
    assert!(o.superclasses(a).contains(&observed));
    assert!(!o.superclasses(TOP).contains(&observed));
}

#[test]
fn a_key_at_a_successor_identifies_rigid_names() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let c = o.add(Atom);
    let d = o.add(Atom);
    let pc = o.add(Possible(c));
    let bd = o.add(And(vec![b, d]));
    let rbd = o.add(Some(2, bd));
    let seven = o.add(Data(
        2,
        Range {
            types: 1,
            literal: Option::Some(7),
        },
    ));
    o.keys.push(Key {
        class: d,
        objects: vec![],
        data: vec![2],
    });
    o.inclusions
        .extend([(a, pc), (c, d), (c, rbd), (a, seven), (b, seven)]);
    assert!(o.superclasses(a).contains(&b));
    let ab = o.add(And(vec![a, b]));
    o.inclusions.insert((ab, BOTTOM));
    assert!(o.superclasses(TOP).contains(&BOTTOM));
}

#[test]
fn folded_existential_cycles_do_not_create_self_edges_or_named_key_values() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let ra = o.add(Some(2, a));
    let self_r = o.add(HasSelf(2));
    let x = o.add(Nominal);
    let y = o.add(Nominal);
    o.inclusions
        .extend([(a, ra), (x, a), (y, a), (self_r, BOTTOM)]);
    o.keys.push(Key {
        class: a,
        objects: vec![2],
        data: vec![],
    });
    assert!(!o.superclasses(x).contains(&y));
    assert!(!o.superclasses(a).contains(&BOTTOM));
    o.chains.push((vec![], 2));
    assert!(o.superclasses(TOP).contains(&BOTTOM));
}

#[test]
fn role_specific_ranges_and_long_chains() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let b = o.add(Atom);
    let rb = o.add(Some(2, b));
    let sb = o.add(Some(3, b));
    let t = o.add(Atom);
    let st = o.add(Some(3, t));
    let rt = o.add(Some(2, t));
    let loop_r = o.add(HasSelf(2));
    o.inclusions.extend([(a, rb), (a, sb), (b, loop_r)]);
    o.ranges.push((2, t));
    o.chains.push((vec![2; 32], 4));
    let via_chain = o.add(Some(4, t));
    assert!(o.superclasses(a).contains(&via_chain));
    assert!(o.superclasses(a).contains(&rt));
    // In this ontology even an s-filler requires an r-loop, hence the range.
    assert!(o.superclasses(a).contains(&st));
    o.inclusions.remove(&(b, loop_r));
    assert!(!o.superclasses(a).contains(&st));
}

#[test]
fn functional_superproperty_combines_constraints_only_on_the_same_subject() {
    let mut o = Ontology::default();
    let a = o.add(Atom);
    let t = o.add(Data(
        2,
        Range {
            types: 3,
            literal: None,
        },
    ));
    let v = o.add(Data(
        3,
        Range {
            types: 1,
            literal: Option::Some(9),
        },
    ));
    let result = o.add(Data(
        2,
        Range {
            types: 1,
            literal: Option::Some(9),
        },
    ));
    o.inclusions.extend([(a, t), (a, v)]);
    o.data_inclusions.extend([(2, 4), (3, 4)]);
    assert!(!o.superclasses(a).contains(&result));
    o.functional.insert(4);
    assert!(o.superclasses(a).contains(&result));
    o.data_ranges.push((
        2,
        Range {
            types: 2,
            literal: None,
        },
    ));
    assert!(o.superclasses(a).contains(&BOTTOM));
}
