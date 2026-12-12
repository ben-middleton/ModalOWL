#!/usr/bin/env python3
"""Build against the jars of the selected Protégé Desktop distribution."""
import argparse
import os
import platform
import shutil
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = HERE / 'build'
JAR = BUILD / 'modalowl.jar'


def installation():
    home = Path(os.environ.get('PROTEGE_HOME', '/Applications/Protégé.app/Contents'))
    if (home / 'Contents').is_dir():
        home = home / 'Contents'
    if not (home / 'bundles/protege-editor-owl.jar').exists():
        raise SystemExit('Set PROTEGE_HOME to a Protégé Desktop installation containing bundles/ and plugins/.')
    return home


def dependencies(home):
    libs = BUILD / 'lib'
    libs.mkdir(parents=True, exist_ok=True)
    jars = sorted((home / 'bundles').glob('*.jar'))
    hermit, = (home / 'plugins').glob('org.semanticweb.hermit*.jar')
    jars.append(hermit)
    embedded = []
    for jar in (home / 'bundles/owlapi-osgidistribution.jar', hermit):
        with ZipFile(jar) as z:
            for item in z.namelist():
                if item.endswith('.jar'):
                    path = libs / Path(item).name
                    path.write_bytes(z.read(item))
                    jars.append(path)
                    if path.name.startswith(('rdf4j-model-', 'rdf4j-util-', 'rdf4j-rio-api-',
                            'rdf4j-rio-datatypes-', 'rdf4j-rio-languages-', 'rdf4j-rio-turtle-',
                            'rdf4j-rio-rdfxml-', 'commons-io-', 'commons-codec-')):
                        embedded.append(path)
    return jars, embedded


def java_platform():
    os_name = {'Darwin': 'macos', 'Linux': 'linux', 'Windows': 'windows'}[platform.system()]
    return os_name


def manifest(headers):
    # JAR manifest continuation lines are limited to 72 bytes.
    lines = ['Manifest-Version: 1.0']
    for name, value in headers.items():
        line = name + ': ' + value
        lines.append(line[:70])
        lines.extend(' ' + line[i:i+69] for i in range(70, len(line), 69))
    return '\r\n'.join(lines) + '\r\n\r\n'


def build():
    jars, embedded = dependencies(installation())
    subprocess.run(['cargo', 'build', '--release', '--locked'], cwd=ROOT, check=True)
    cp = os.pathsep.join(map(str, jars))
    classes = BUILD / 'classes'
    if classes.exists():
        shutil.rmtree(classes)
    classes.mkdir()
    src = HERE / 'src/main'
    subprocess.run(['javac', '--release', '11', '-encoding', 'UTF-8', '-cp', cp, '-d', str(classes),
                    *map(str, sorted(src.glob('java/**/*.java')))], check=True)
    headers = {
        'Bundle-ManifestVersion': '2', 'Bundle-SymbolicName': 'org.modalowl;singleton:=true',
        'Bundle-Version': '0.5.0', 'Bundle-Category': 'protege', 'Bundle-Name': 'Modal OWL 2 EL',
        'Require-Bundle': 'org.protege.editor.owl,org.protege.editor.core.application,org.semanticweb.owl.owlapi,org.semanticweb.hermit,com.google.guava',
        'Import-Package': 'org.slf4j,javax.xml.parsers,javax.xml.datatype,javax.xml.namespace,org.xml.sax,org.xml.sax.helpers,org.xml.sax.ext,org.w3c.dom,javax.xml.validation,javax.xml.transform,javax.xml.transform.dom,javax.xml.transform.stream',
        'Bundle-ClassPath': ','.join(['.'] + ['lib/' + j.name for j in embedded])
    }
    binary = 'modalowl.exe' if os.name == 'nt' else 'modalowl'
    with ZipFile(JAR, 'w', ZIP_DEFLATED) as z:
        z.writestr('META-INF/MANIFEST.MF', manifest(headers))
        for base in (classes, src / 'resources'):
            for file in sorted(base.rglob('*')):
                if file.is_file():
                    z.write(file, file.relative_to(base))
        for dep in embedded:
            z.write(dep, 'lib/' + dep.name)
        z.write(ROOT / 'target/release' / binary, 'native/' + java_platform() + '/' + binary)
    (BUILD / 'classpath').write_text(os.pathsep.join([str(JAR), cp]))
    print(JAR)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test', action='store_true')
    parser.add_argument('--test-ui', action='store_true', help='also exercise the stock Protégé axiom editors (requires a display)')
    args = parser.parse_args()
    build()
    if args.test or args.test_ui:
        tests = BUILD / 'tests'
        tests.mkdir(exist_ok=True)
        cp = (BUILD / 'classpath').read_text()
        subprocess.run(['javac', '--release', '11', '-cp', cp, '-d', str(tests),
                        *map(str, sorted(HERE.glob('src/test/java/**/*.java')))], check=True)
        subprocess.run(['java', '-Dlogback.configurationFile=modalowl-cli-log.xml', '-ea', '-cp', os.pathsep.join([str(tests), cp]),
                        'org.modalowl.IntegrationTest'], cwd=ROOT, check=True)
        home = installation()
        with tempfile.TemporaryDirectory() as cache:
            fragment = Path(cache) / 'editor-test.jar'
            with ZipFile(fragment, 'w') as test_bundle:
                test_bundle.writestr('META-INF/MANIFEST.MF', manifest({'Bundle-ManifestVersion': '2',
                    'Bundle-SymbolicName': 'org.modalowl.test', 'Fragment-Host': 'org.modalowl',
                    'Import-Package': 'javax.swing,javax.swing.event,javax.swing.text,javax.swing.tree'}))
                for file in tests.glob('org/modalowl/EditorUITest*.class'):
                    test_bundle.write(file, file.relative_to(tests))
            runtime = os.pathsep.join([str(tests), str(home / 'bundles/org.apache.felix.main.jar')])
            logging = HERE / 'src/main/resources/modalowl-cli-log.xml'
            # Protégé's dock layout serializer on JDK 17 uses this JDK XML package when closing a workspace.
            desktop_options = ['--add-exports=java.xml/com.sun.org.apache.xml.internal.serialize=ALL-UNNAMED'] if args.test_ui else []
            if args.test_ui and platform.system() == 'Darwin':
                desktop_options.append('--add-exports=java.desktop/com.apple.laf=ALL-UNNAMED')
            smoke = subprocess.run(['java', *desktop_options, '-Djava.awt.headless=' + ('false' if args.test_ui else 'true'), '-Dlogback.configurationFile=' + str(logging),
                '-Duser.home=' + cache, '-cp', runtime, 'org.modalowl.BundleTest', str(home), str(Path(cache) / 'felix'), str(JAR), str(fragment), 'ui' if args.test_ui else 'headless'],
                cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE, timeout=90)
            if smoke.stdout.strip().splitlines()[-1] != 'true':
                raise SystemExit('Incorrect answer from the packaged OSGi bundle')
            print('Packaged OSGi extensions and native classification passed.')
